# How often must a bounded-delay parity test accept?

[The paper proof](../polymaps/EntryTradeoff.md) gives matching orders
for every memory length h and delay L. Among tests that accept only
at ones and guarantee a hit by L shifts from each one, the minimum
fraction of accepted odd residues is Θ(1/min(h,L+1)). When L grows
and h/(L+1) tends to infinity, the minimum is asymptotic to 2/(L+1).

The construction varies the lookahead with the initial run length.
It achieves linear delay at density O(1/h). With longer windows,
rare markers give nearly regular spacing. Under the code hypotheses
in the note, the linear delay transfers to simulation on all odd
inputs. The mirror and +5 share the ordinary parity bijection. This
tool does not distinguish their escape or cycles. No Lean claim.
