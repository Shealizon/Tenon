# PyPI distribution

The workflow in `publish-pypi.yml` syncs stable GitHub Releases to `tenon-lean`.
It reuses the tested distributions byte for byte. Do not keep a PyPI token in this repository.

1. Start the release branch from a commit containing this workflow and `.github/pypi_release.py`.
   Tag that commit or a descendant with a stable version such as `v1.2.3`.
2. Stage the wheel, source distribution and `SHA256SUMS` on a release draft.
   Use `tenon_lean-1.2.3-py3-none-any.whl` and `tenon_lean-1.2.3.tar.gz` for this example.
   Include one `sha256sum` line per distribution. Keep the tested artifacts unchanged.
3. Publish the stable release through GitHub or an authenticated maintainer CLI.
   A tag push alone does not publish. GitHub suppresses downstream workflow events for
   releases created using another workflow's default `GITHUB_TOKEN`.
4. Check **Actions → Sync release to PyPI**. The read-only job checks the tag,
   release identity, GitHub digests, checksum file, package metadata and existing PyPI files.
   Only missing files reach the isolated publishing job. The final job compares the public
   PyPI hashes for both files. Drafts and pre-releases cannot upload.

To inspect an existing release, use **Run workflow** on `main` with its tag.
That route checks the artifact transfer and public hashes without publishing or requesting an ID token.
After a transient failure, re-run **all jobs** of the original release run to check for partial uploads.
Stop and investigate if a digest differs. Never replace a published distribution.

Trusted Publishing is restricted to `Shealizon/Tenon`, workflow `publish-pypi.yml`,
environment `pypi` (version tags only). Keep repository write and tag creation access limited to
trusted maintainers. Changes to the owner, repository, workflow filename or environment
must also be reflected in the project's PyPI Publishing settings.
