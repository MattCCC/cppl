#include "io.hpp"
#include "law.hpp"

#include <atomic>
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <future>
#include <ios>
#include <limits>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
namespace math {
namespace {
using std::to_string;
struct Task {
    string source, id;
    Path file;
    size_t start, end;
};
using Metadata = std::unordered_map<string, std::pair<string, string>>;
Metadata roles(const Path& file) {
    Metadata result;
    rows(file, [&](const string& line) {
        auto f = split(line);
        check(f.size() == 2 || f.size() == 3, "role signature");
        check(result.emplace(f[0], std::pair{f[1] == "-" ? "" : f[1], f.size() == 3 ? f[2] : "prop"}).second,
              "duplicate role");
    });
    return result;
}
void worker(const Task& task, const Path& dir, const Metadata& metadata) {
    const auto base = (dir / task.id).string();
    auto data = create(base + ".gz"), templates = create(base + ".templates.gz"),
         expressions = create(base + ".law.in.gz"), index = create(base + ".tsv"), direct = create(base + ".direct");
    std::ifstream in(task.file, std::ios::binary);
    in.seekg(static_cast<std::streamoff>(task.start));
    size_t offset = task.start, count = 0, position = 0;
    string chunks, pending, forms;
    const auto flush = [&] {
        if (!count)
            return;
        auto raw = member(chunks);
        position += raw.size();
        data << raw;
        templates << member(pending);
        expressions << member(forms);
        chunks.clear();
        pending.clear();
        forms.clear();
        count = 0;
    };
    string line;
    while (offset < task.end) {
        check(bool(std::getline(in, line)) && !in.eof(), "short D1 record");
        size_t length = line.size() + 1, at = offset;
        offset += length;
        auto f = split(line);
        check(f.size() == 7 && f[0] == "D1" && f[1] == (task.source == "lean" ? "lean" : "rocq"), "D1 header");
        if (task.source == "mathcomp" && !f[2].starts_with("mathcomp."))
            continue;
        check(task.source != "stdlib" || f[2].starts_with("Stdlib."), "namespace");
        const auto& [telescope, sort] = metadata.at(f[2]);
        Record r{task.source, f[2], f[3], f[5], f[6], lower(f[4], task.source, f[3], telescope, sort), {}};
        r.draft = emit(r);
        const auto& law = r.law;
        const auto& target = law[law.result];
        const auto& head = target.kind == "apply" ? law[target[0]] : target;
        const string prefix = r.key() + "\t";
        if (r.draft.missing.empty()) {
            check(r.draft.text.find("{{") == string::npos, "incomplete direct statement");
            direct << prefix << r.draft.text << '\n';
        }
        Set slots;
        if (!r.draft.text.empty()) {
            pending += prefix + display(r, &slots) + "\n";
            forms += prefix + surface(r) + "\n";
        }
        index << prefix << at << '\t' << length << '\t' << position << '\t' << count << '\t' << csv(law.gaps) << '\t'
              << target.tag << '\t' << head.token << '\t' << r.origin << '\t' << law.binders.size() << '\t'
              << law.nodes.size() << '\t' << csv(r.draft.missing) << '\t' << csv(slots) << '\n';
        chunks += r.serialize() + '\n';
        if (++count == 128)
            flush();
    }
    check(offset == task.end, "incomplete input");
    flush();
    data.close();
    templates.close();
    expressions.close();
    index.close();
    direct.close();
    save(base + ".end", to_string(position) + "\n");
}
} // namespace
void build(const Strings& args) {
    check(args.size() == 4, "build INPUT OUTPUT ROLES JOBS");
    Path dir = args[1];
    size_t jobs = number(args[3]);
    check(jobs >= 1 && jobs <= 8, "job limit");
    check(std::filesystem::create_directory(dir), "existing DAG");
    std::vector<Task> tasks;
    auto partition = [&](const string& source, const string& name, size_t count) {
        const Path file = Path(args[0]) / ("math-" + name + ".ir");
        auto bytes = std::filesystem::file_size(file);
        check(bytes <= (1ULL << 40), "input size");
        std::ifstream in(file, std::ios::binary);
        size_t start = 0;
        for (size_t i = 1; i <= count; ++i) {
            size_t end = bytes * i / count;
            if (end < bytes) {
                in.seekg(static_cast<std::streamoff>(end));
                in.ignore(std::numeric_limits<std::streamsize>::max(), '\n');
                check(bool(in) && in.tellg() >= 0, "unexpected end");
                end = static_cast<size_t>(in.tellg());
            }
            check(start < end, "empty partition");
            tasks.push_back({source, source + (i < 10 ? "-0" : "-") + to_string(i), file, start, end});
            start = end;
        }
    };
    partition("stdlib", "rocq", 1);
    partition("mathcomp", "boot", 1);
    partition("lean", "public", 32);
    const auto lean = roles(Path(args[2]) / "lean.roles"), rocq = roles(Path(args[2]) / "rocq.roles");
    std::atomic<size_t> cursor{};
    std::vector<std::future<void>> workers;
    for (size_t i = 0; i < jobs; ++i)
        workers.push_back(std::async(std::launch::async, [&] {
            for (;;) {
                size_t next = cursor.fetch_add(1);
                if (next >= tasks.size())
                    return;
                const auto& t = tasks[next];
                worker(t, dir, t.source == "lean" ? lean : rocq);
            }
        }));
    for (auto& job : workers)
        job.get();
    auto manifest = create(dir / "shards");
    for (const auto& t : tasks)
        manifest << t.id << '\t' << t.start << '\t' << t.end << '\n';
    manifest.close();
}
} // namespace math
