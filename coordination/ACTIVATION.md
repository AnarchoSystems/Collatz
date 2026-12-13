# External contribution activation marker

Status: closed

External contributions are **not open**. Activation requires a visible issue or PR specifying the proposed policy,
its decision status, and Markus's explicit recorded approval, as well as
tested tooling and permissions. Agents never edit this marker or infer
activation from a branch merge or disappearance. The marker alone does not
enable external grants: `scripts/lease.py` rejects them unconditionally.
