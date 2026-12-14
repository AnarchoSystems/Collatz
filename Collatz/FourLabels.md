# Four bits for a wider cycle range

[Issue 31](https://github.com/AnarchoSystems/Collatz/issues/31) asks how
to encode shortcut trajectories in [m, 16m/5]. The label of a position
is the number of earlier even steps in its 65-step block modulo four.
A short return to the region of parity ambiguity must change this label.
