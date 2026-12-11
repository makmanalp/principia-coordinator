import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from principia import config  # noqa: E402


def make_cfg(user="mali", maintainers=("anton", "progress-critic-agent")):
    return config.Config(user, "0123456789abcdef0123456789abcdef", maintainers, sessions_dir="/nonexistent")


@pytest.fixture(autouse=True)
def cfg(request):
    """Unit tests use a fixed config, never the local principia.toml (network tests load the real one)."""
    if request.node.get_closest_marker("network"):
        config.set_config(None)
        yield None
    else:
        c = make_cfg()
        config.set_config(c)
        yield c
    config.set_config(None)
