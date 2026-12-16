# Tropical simulation: the missing expanding clock

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

Source: Marcel Moosbrugger, [Positivity Is Undecidable for Polynomial Maps](https://arxiv.org/abs/2612.22225), submitted 14 December 2026. Its abstract describes a log/max-plus simulation whose error is suppressed by an auxiliary coordinate repeatedly squared. This note does not import the undecidability theorem into Collatz.

**Paper observation.** For the shortcut map T_b, on positive odd n with 3n+b>0, log T_b(n)=log n+log(3/2)+log(1+b/(3n)); on even n, log T_b(n)=log n−log 2. Thus for b>0, log T_b^t(n) ≤ log(n+b)+t log 3, since T_b(z)+b ≤3(z+b). For b<0 in the positive domain the same upper bound holds with |b|. In particular log T_b^t(n)/2^t →0 for fixed n, for b=1,−1,5.

The auxiliary exponentially growing logarithmic unit used in the polynomial construction cannot be supplied by an ordinary orbit coordinate. A simulation based on these rescaled lengths degenerates. This does not exclude other encodings or establish decidability of the scalar map. The gap is a structural contrast with the polynomial positivity construction, not a hardness reduction.
