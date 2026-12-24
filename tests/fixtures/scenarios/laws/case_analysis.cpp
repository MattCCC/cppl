// SPEC: CASE-001, CASE-005, EDGECASE-018
// A proof by cases needs every state, or evidence that one cannot occur.
#include <optional>
#include <variant>

enum class Light : unsigned char { red, amber, green };

pure unsigned code(Light l) {
    return static_cast<unsigned>(l);
}

proof true_every_state_and_the_rest(Light l)
    proves (Eq<bool>(true, true))
{
    cases l {
        Light::red => {
            refl;
        }

        Light::amber => {
            refl;
        }

        Light::green => {
            refl;
        }

        unnamed(value) => {
            refl;
        }
    }
}

// An object of `Light` may hold a value no enumerator names.
proof false_named_states_are_all(Light l)
    proves (code(l) <= 2u)
{
    cases l {
        Light::red => {
            refl;
        }

        Light::amber => {
            refl;
        }

        Light::green => {
            refl;
        }
    }
}

proof true_optional_states(const std::optional<unsigned>& o)
    proves (o.has_value() == o.has_value())
{
    cases o {
        some(x) => {
            refl;
        }

        none => {
            refl;
        }
    }
}

proof false_optional_without_none(const std::optional<unsigned>& o)
    proves (o.has_value())
{
    cases o {
        some(x) => {
            refl;
        }
    }
}

proof false_optional_with_a_wrong_arm(const std::optional<unsigned>& o)
    proves (o.has_value())
{
    cases o {
        some(x) => {
            refl;
        }

        none => {
            refl;
        }
    }
}

proof false_variant_without_valueless(const std::variant<unsigned, bool>& v)
    proves (v.index() < 2u)
{
    cases v {
        alternative<0>(x) => {
            refl;
        }

        alternative<1>(b) => {
            refl;
        }
    }
}
