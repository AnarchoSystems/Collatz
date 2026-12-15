# Repeated prime losses on escape

An informal consequence of TurnHits.escape_deadline. Write h = floor(log2 x).
For each integer k ≥ 1 and t ≥ 7^k (5h+74), an injective shortcut trajectory
from x has more than 3k hits by time t (inputs numbered 0 through t−1).
Indeed the deadline bounds t/(5h+74) by (11/6)^F for F hits, while
(11/6)^3 = 1331/216 < 7. Assign one witnessing prime in {5,7,11}
to each hit. Some prime occurs at least k+1 times, with each occurrence
followed by disappearance from both the next state and that state plus one.
The observations are y on odd inputs and y+1 on even inputs. This does
not force recurrent divisibility of unshifted orbit values alone, nor
does it rule out escape. The corollary has no cycle premise or conclusion.
