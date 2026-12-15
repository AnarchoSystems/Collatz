# Low returns and factor counts on prefixes

**Lean helpers (PR #162, scheduled result 1), formal-pending.** Module
[LocalFactors.lean](../LocalFactors.lean), namespace `Collatz.Factors`.
Not compiled here. The module depends on `run`, `run_add`, `block` and
`ahead` from `Collatz.Factors`.

`ManyBefore x k m N` means there are m dates below N whose length-k parity
blocks `block (run x ·) k` are pairwise different.

* `shift_before`: if s + W ≤ N and `ManyBefore (run x s) k m W`, then
  `ManyBefore x k m N`. A count found in a later window transfers to the
  whole prefix.
* `low_dates`: suppose every date s with s + W ≤ N and run x s < 2^(2h)
  returns below 2^h within W steps. Suppose also x < 2^(2h) and
  j(W+h) ≤ N. Then there is an endTime ≤ j(W+h) with run x endTime < 2^(2h)
  and j·h strictly increasing dates before endTime, all at states
  < 2^(2h). Each round waits for a low return t and then uses the h dates
  t, …, t+h−1. These stay below 2^(2h) because one step multiplies by at
  most a factor bounded via `ahead` and 3^h ≤ 4^h.

## Role and open obligations

These lemmas are bookkeeping for a transfer argument. Suppose states that
stay high produce many distinct factors. Then distinct prefixes either
produce many factors directly or return low repeatedly, and repeated low
visits supply many distinct low states. The arithmetic estimate for high
intervals is not part of this result. The lemmas hold for any map with the
same one-step growth bound, so the mirror and +5 analogues pass. By
themselves they say nothing about cycles or escape.
