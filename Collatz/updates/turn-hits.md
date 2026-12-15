# Which small factors must disappear and return?

15 December 2026. A [small factor](small-hits.md) can persist in y
during halvings or in y+1 during odd steps. [TurnHits.lean](../TurnHits.lean)
counts a hit only when one of 5,7,11 divides y at an odd input or y+1
at an even input. The prime then divides neither T(y) nor T(y)+1
(leaves). Thus successive hits of that prime require fresh entries.

**Checked in Std.** Every injective orbit has hits arbitrarily late
(escape). By finite pigeonhole some one prime therefore leaves and
returns infinitely often. On a closed lap of length t with all states
at least 32 and y+1 < 77·3^(H+1) throughout, the hit count F satisfies

    t ≤ 4(10+H) F.

The floor follows for nontrivial cycles by the finite descent argument
in [SmallHits.cycle](../SmallHits.lean). The maximum enters only to
bound certain runs, so this gives no uniform positive density on escape.

## Where the factor 77 enters

Use the same 385 residues and both parity edges as before. Set c(y)=1
when y is odd and 77 divides y+1, and zero otherwise. The new potential
uses base 12 digits. Starting at zero, update each entry to the maximum
of its old value and the two successor scores plus 2b−1−10 hit(y)−c(y)
for branch bit b. The kernel checks the resulting inequalities.

A terminal streak of s positive c-values gives 77·3^s dividing the
current state plus one (power), since each odd step multiplies that
quantity by 3/2. When the streak ends, the current input is even and
gives a hit (ends). Thus each completed streak can be counted at its
end. The budget theorem bounds twice the odd count by the length,
ten times the hits, completed streak lengths, the unfinished streak
and the potential difference. On a cycle, repeating laps absorbs
the final H allowance. On escape, after any last hit, prefixes ending
just after an even input would have twice the odd count at most the
length plus eleven. This contradicts eventual multiplier growth.

## Controls

The table fails on the odd branch at 1 for the mirror and +5, and
at 3 for +7. The +5 fixed phase 5 also defeats disappearance since
its successor is 10. Direct iteration with the unchanged hit definition
counts zero on the ordinary lap through 1, three through mirror 5,
four through mirror 17, two through +5 start 19 and three through
+47 start 65. The necessary hit condition alone allows these cycles.
How expensive are the fresh entries when measured against the exact
[correction factors](sharp-cylinder.md) between their sites?
