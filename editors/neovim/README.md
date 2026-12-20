# C++L for Neovim

A thin Neovim client for [`cppl-lsp`](../../tools/cppl-lsp/README.md). It
registers the `cppl` filetype, starts the server through Neovim's built-in LSP
client, and enables format-on-save and format-on-type. It owns no C++L
semantics.

Requires Neovim 0.10 or newer (for `vim.lsp.start` and `vim.fs`).

## Install

With `lazy.nvim`:

```lua
{
  "MattCCC/cppl",
  config = function(plugin)
    vim.opt.runtimepath:append(plugin.dir .. "/editors/neovim")
    require("cppl").setup()
  end,
}
```

With `packer.nvim`:

```lua
use({
  "MattCCC/cppl",
  rtp = "editors/neovim",
  config = function()
    require("cppl").setup()
  end,
})
```

Or, without a plugin manager, put this directory on your `runtimepath`:

```lua
vim.opt.runtimepath:append("/path/to/cppl/editors/neovim")
require("cppl").setup()
```

## Configuration

All options are optional; the defaults work in a checkout that has been built.

```lua
require("cppl").setup({
  -- Empty prefers <project>/build/dev/bin/cppl-lsp, then cppl-lsp on PATH.
  server_path = "",
  -- Forwarded as `--clang`; empty uses cppl-lsp's own default.
  clang_path = "",
  -- Forwarded as repeated `--clang-arg`, after the flags the file's
  -- compile_commands.json entry gives it, which are read automatically.
  clang_arguments = { "-std=c++20" },
  format_on_save = true,
  -- Lay out the statement just finished when `}` or `;` is typed.
  format_on_type = true,
  -- Verification status over each Law, proof and verified function.
  code_lens = true,
  -- Neovim's own LSP completion as you type (0.11 and newer); false leaves
  -- completion to a completion plugin.
  completion = true,
  -- Fold by the server's folding ranges (0.11 and newer), all folds open at
  -- first; false leaves the window's folding as you configured it.
  folding = true,
  -- Parameter names at arguments and `auto`'s deduced types, inline.
  inlay_hints = true,
})
```

The project root is detected by searching upward for `CMakeLists.txt` or
`.git`, and one server is shared by all buffers under the same root.

## What works

Diagnostics, formatting (`vim.lsp.buf.format`), format-on-save and code
actions, all from the server.

Neovim has no on-type formatting of its own. So when `}` or `;` is typed,
`setup()` asks the server for its on-type edits and applies them, laying out
the statement just finished as VS Code does. Set `format_on_type = false` to
turn this off.

Syntax coloring comes from [`syntax/cppl.vim`](syntax/cppl.vim), which sources
the bundled C++ syntax and adds only the C++L contextual words. On top of that,
the server's semantic tokens color every name by what Clang says it names
(`@lsp.type.function.cppl`, `@lsp.type.parameter.cppl`, ...), with Neovim's
default links.

C++L's words, including proof statements spelled like C++ declarations such as
`exact h;` and `contradiction name;`, come as `@lsp.type.keyword.cppl`.
`setup()` links that group to `Statement`, like the syntax file's own proof
words.

`vim.lsp.buf.hover()` (`K`) shows what Clang knows of a name, or a C++L
declaration as written with what became of its obligations; inside a `cases`
or `decompose` arm block it shows the subject's states, and completion offers
the arms still owed. Elsewhere completion offers what Clang would accept, and
C++L's declarations, proof statements and clauses where the grammar admits
them. On Neovim 0.11 and newer `setup()` turns on Neovim's own LSP completion
for C++L buffers (`completion = false` leaves it to a completion plugin, which
reads the same answers through `vim.lsp`). `vim.lsp.buf.signature_help()`
(`<C-s>` in insert mode on Neovim 0.11) shows the signatures of the call being
written.

Each Law, proof and verified function shows its verification status as a code
lens over its name -- `PROVEN`, `TRUSTED`, `UNRESOLVED` and why -- refreshed
when the buffer is entered, left insert mode or written; `code_lens = false`
turns this off.

`vim.lsp.buf.definition()`, `declaration()`, `type_definition()` and
`implementation()` are answered by Clang over the file's projection; with the
client attached, `CTRL-]` jumps to the definition too, through Neovim's LSP
`tagfunc`. `vim.lsp.buf.references()` (`grr` in Neovim 0.11) covers every open
C++L buffer and the headers each includes, and `vim.lsp.buf.document_highlight()`
marks each occurrence of the name under the cursor. `vim.lsp.buf.document_symbol()`
(`gO` in Neovim 0.11) lists the document's outline: its C++ declarations and its
Laws, proofs and refinement types.

On Neovim 0.11 and newer, `setup()` folds C++L buffers by the server's folding
ranges (`foldexpr` set to `vim.lsp.foldexpr()`). Folds cover C++ bodies,
`#include` runs, conditional branches, comment blocks, proof bodies, `cases`
arms, and multi-line Laws and refinement types. Every fold starts open, and
`zc`, `zo` and `zM` work as usual.

`setup()` also turns on inlay hints for C++L buffers
(`vim.lsp.inlay_hint.enable()`). Each argument shows the name of the parameter
it is passed to, unless it already spells that name. Each variable declared
`auto` shows the type it was deduced as. A call inside a Law's proposition is
annotated where the Law writes it. `inlay_hints = false` leaves them off.

The server also answers `textDocument/selectionRange`: each step selects a
construct that holds the one before it, whether Clang parsed it or the C++L
recognizer found it. A Neovim version that asks for selection ranges can use
this to expand a visual selection.

`vim.lsp.buf.rename()` renames the name under the cursor in every file of the
workspace, and `vim.lsp.buf.workspace_symbol()` searches their declarations. A
rename the server cannot make whole is refused with its reason, and nothing
is changed -- see "Rename" in the
[`cppl-lsp` README](../../tools/cppl-lsp/README.md).

## Troubleshooting

`:checkhealth vim.lsp` shows whether the client attached. If it did not, the
server binary was not found: build it with `make build`, or set `server_path`.
`:LspLog` has the server's stderr.
