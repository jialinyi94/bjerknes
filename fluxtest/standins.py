"""Extend the stand-ins of cloud/ by what the newer CLOUDSC in the main branch of OpenIFS reads. The constants stay the
same. Usage: standins.py INPUT OUTPUT"""
import re
import sys

text = open(sys.argv[1]).read()


def wrap(text, module, kind, variable, extra=()):
    """Move the constants of `module` to another module, and add a variable that holds them all as components."""
    start = text.index(f"module {module}\n")
    end = text.index(f"end module {module}\n", start) + len(f"end module {module}\n")
    old = text[start:end]
    names = re.findall(r"(?:::|,)\s*&?\s*&?\s*(\w+) = ", old.split("implicit none")[1].replace("\n", " "))
    new = old.replace(f"module {module}\n", f"module {module}_values\n")
    new += f"\n! The same under other names.\nmodule {module}_renamed\n"
    new += "".join(f"  use {module}_values, only : v_{n} => {n}\n" for n in names)
    new += f"end module {module}_renamed\n"
    new += f"\nmodule {module}\n  use parkind1, only : jprb\n  use {module}_values\n  use {module}_renamed\n"
    new += f"  implicit none\n  type {kind}\n"
    new += "".join(f"    real(kind=jprb) :: {n} = v_{n}\n" for n in names)
    new += "".join(f"    real(kind=jprb) :: {n} = {v}\n" for n, v in extra)
    new += f"  end type {kind}\n  type({kind}), save, target :: {variable}\nend module {module}\n"
    return text[:start] + new + text[end:]


text = wrap(text, "yomcst", "tcst", "yrcst", [("rlmlt", "v_rlstt - v_rlvtt")])
text = wrap(text, "yoethf", "tthf", "yrthf")
for a, b in (("cloudinhom = 0", "cloudinhom = 0, fallspeed = 0"),
             ("    logical :: lmfdsnow = .true.\n", "    logical :: lmfdsnow = .true.\n    integer :: njkt3 = 1, njkt6 = 1\n")):
    assert text.count(a) == 1
    text = text.replace(a, b)
open(sys.argv[2], "w").write(text)
