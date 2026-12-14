# Prime reuse by gap

For a window of n odd jumps, let B_d be the lcm of all unsigned
corrections of length d. The goal in #22 is to apply
`Waves.gap_product` to the chain identity from [PrimeReuse](PRIME_REUSE.md)
with one factor |c| B_d per gap and then remove |c| for primitive
trajectories when 3 does not divide c.
