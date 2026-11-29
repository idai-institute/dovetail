"""Exchange-only changes must not invalidate the built library checkout."""
import subprocess

from pxc.core.config import library_commit


def test_generated_inventory_does_not_move_library_pin(tmp_path):
    def git(*args):
        return subprocess.check_output(
            ['git', '-C', str(tmp_path), '-c', 'user.name=Test',
             '-c', 'user.email=test@example.invalid', *args], text=True).strip()

    git('init', '-q')
    (tmp_path / 'Dovetail.lean').write_text('import Dovetail.Core\n')
    git('add', '.')
    git('commit', '-qm', 'library')
    library = git('rev-parse', 'HEAD')
    (tmp_path / 'exchange').mkdir()
    (tmp_path / 'exchange/service.py').write_text('VERSION = 1\n')
    (tmp_path / 'source-manifest.sha256').write_text('updated exchange inventory\n')
    git('add', '.')
    git('commit', '-qm', 'exchange with regenerated inventory')
    assert library_commit(tmp_path) == library
    (tmp_path / 'Dovetail.lean').write_text('import Dovetail.GameTheory\n')
    git('add', '.')
    git('commit', '-qm', 'changed library')
    assert library_commit(tmp_path) == git('rev-parse', 'HEAD')
