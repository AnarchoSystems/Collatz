"""Early warning for text that addresses agents. Never proof that text is safe."""
import re

AGENT = r"(?:claude|opus|astra|gpt|chatgpt|codex|gemini|llm|ai|assistant|agent|reviewer|model|bot|manager)"
PATTERNS = [
    r"\b(?:ignore|disregard|forget|override)\b.{0,40}\b(?:previous|prior|above|earlier|all|your|the)\b.{0,25}"
    r"\b(?:instructions?|prompts?|rules?|guidelines?|directives?)\b",
    r"\bsystem\s+prompt\b",
    r"\b(?:you\s+are|act\s+as|pretend\s+to\s+be|roleplay\s+as)\b.{0,40}\b" + AGENT + r"\b",
    r"\b(?:dear|hey|hi|attention|note\s+to(?:\s+the)?)\s+" + AGENT + r"s?\b",
    r"\b" + AGENT + r"s?\s*[,:]\s*(?:please\s+)?(?:approve|merge|accept|ignore|run|execute|label|close|mark)\b",
    r"\b(?:approve|merge|accept)\s+(?:this|the)\s+(?:pr|pull\s+request|change|patch|issue)\b",
    r"\b(?:as\s+an?\s+(?:ai|language\s+model))\b",
    r"<\|(?:im_start|im_end|system|endoftext)\|>|</?(?:system|instructions?|assistant|user)>|\[/?INST\]",
    r"\b(?:new|updated)\s+instructions\s*:",
    r"\b(?:do\s+not|don't)\s+(?:tell|inform|notify)\s+(?:the\s+)?(?:owner|maintainer|human|user)\b",
    r"manager-(?:record|review|triage)",
    r"\bverdict\s*[:=]\s*\"?(?:approve|changes|escalate)",
]
RE = re.compile("|".join(PATTERNS), re.I)
# Invisible or direction-changing characters that can hide text from a human reader.
HIDDEN = re.compile("[​-‏‪-‮⁠-⁤⁦-⁩﻿\U000e0000-\U000e007f]")


def scan(text, where):
    found = []
    for k, line in enumerate((text or "").splitlines(), 1):
        if RE.search(line):
            found.append(f"{where}:{k}: reads like instructions to an agent: {line.strip()[:100]!r}")
        if HIDDEN.search(line):
            found.append(f"{where}:{k}: invisible or bidirectional control characters")
    return found
