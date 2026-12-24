// Volatile storage beside verified code: a member that is not volatile is read
// as any other, a pointer to volatile storage is compared without reading it,
// and a plain write is an effect that nothing here relies on afterwards.
struct Device {
    volatile unsigned data;
    unsigned identity;
};

struct Registers {
    unsigned status;
    int level;
};

verified bool read_beside_a_volatile_member(const Device* p)
    expects (readable(p))
    ensures (result)
{
    return p->identity == p->identity;
}

verified bool compared(const volatile Registers* p)
    ensures (result == (p != nullptr))
{
    return p != nullptr;
}

// An operand that is not evaluated reads nothing.
verified bool named_without_a_read(const volatile Registers* p)
    expects (readable(p))
    ensures (result)
{
    const decltype(p->level) one = 1;
    return sizeof(p->status) == sizeof(unsigned) && noexcept(p->status) && one == 1;
}

verified void reset(volatile Registers* p)
    expects (writable(p))
    ensures (true)
{
    p->status = 0u;
    p->level = 1;
}

verified unsigned written(volatile Registers* p, unsigned status)
    expects (writable(p))
    ensures (result == status)
{
    p->status = status;
    return status;
}

// A function that is not verified reads volatile storage as C++ has it.
unsigned polled(const volatile Registers* p) {
    return p->status + p->status;
}

int main() {
    const Device device{1u, 2u};
    Registers registers{5u, 6};
    if (!read_beside_a_volatile_member(&device) || !compared(&registers) || !named_without_a_read(&registers)) {
        return 1;
    }
    reset(&registers);
    if (registers.status != 0u || registers.level != 1) {
        return 2;
    }
    if (written(&registers, 3u) != 3u || polled(&registers) != 6u) {
        return 3;
    }
    return 0;
}
