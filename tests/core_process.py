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
        version = response["protocolVersion"]
        assert type(version) is int and version == 1, response
        self.calls += 1
        return response

    def submit_json(self, request):
        return self.submit(json.dumps(request))

    def request(self, operation, data, result=None):
        request = dict(protocolVersion=1, operation=operation, input=data)
        if result is not None:
            request["result"] = result
        return self.submit_json(request)


def expect_verdict(response, *, valid, errors=None):
    assert response["ok"] is True and response["valid"] is valid, response
    diagnostics = response["errors"]
    assert isinstance(diagnostics, list) and all(isinstance(item, str) for item in diagnostics), response
    assert (diagnostics == []) is valid, response
    if errors is not None:
        assert diagnostics == list(errors), (errors, response)


def expect_rejection(response, code):
    assert response["ok"] is False and isinstance(response["error"], str), response
    assert response["error"].partition(":")[0] == code, (code, response)
