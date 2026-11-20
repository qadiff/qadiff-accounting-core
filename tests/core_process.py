"""Shared subprocess harness for the executable contract tests."""
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_BINARY = ROOT / ".lake/build/bin/accounting-core"


class CoreProcess:
    def __init__(self, binary=DEFAULT_BINARY):
        self.binary = binary
        self.calls = 0

    def submit(self, raw):
        completed = subprocess.run(
            [self.binary], input=raw, encoding="utf-8", capture_output=True, check=True, timeout=30
        )
        response = json.loads(completed.stdout)
        assert response["protocolVersion"] == 1, response
        self.calls += 1
        return response

    def request(self, operation, data, result=None):
        request = dict(protocolVersion=1, operation=operation, input=data)
        if result is not None:
            request["result"] = result
        return self.submit(json.dumps(request))
