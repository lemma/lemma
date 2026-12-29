"""Find an exact Core verification published by a successful main-branch Quality run."""

import http.client
import json
import os
import re
import sys
import urllib.parse
import urllib.request


def previous_run(get, repository, key):
    if not re.fullmatch(r"[a-f0-9]{64}", key):
        raise ValueError("invalid verification fingerprint")
    name = f"verified-core-{key}"
    page = get("artifacts?" + urllib.parse.urlencode({"name": name}))
    for artifact in page["artifacts"]:
        if artifact["name"] != name or artifact["expired"] is not False:
            continue
        origin = artifact.get("workflow_run")
        if not origin or origin.get("head_branch") != "main":
            continue
        run = get(f"runs/{int(origin['id'])}")
        if (
            run["id"] == origin["id"]
            and run["repository"]["full_name"] == repository
            and run["head_repository"]["full_name"] == repository
            and run["path"] == ".github/workflows/quality.yml"
            and run["event"] == "push"
            and run["head_branch"] == "main"
            and run["conclusion"] == "success"
            and run["head_sha"] == origin["head_sha"]
        ):
            return run["id"]
    return None


def main():
    repository = os.environ["GITHUB_REPOSITORY"]
    base = f"{os.environ['GITHUB_API_URL']}/repos/{repository}/actions/"

    def get(path):
        request = urllib.request.Request(
            base + path,
            headers={"Authorization": f"Bearer {os.environ['GH_TOKEN']}"},
        )
        with urllib.request.urlopen(request, timeout=15) as response:
            return json.load(response)

    try:
        run = previous_run(get, repository, sys.argv[1])
    except (OSError, http.client.HTTPException, ValueError, KeyError, TypeError) as error:
        print(f"::warning::Cannot confirm Core verification ({error}). Verifying in full.")
        run = None
    if run is not None:
        print(f"Reusing successful Core verification from {repository} run {run}")
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("hit=true", file=output)


if __name__ == "__main__":
    main()
