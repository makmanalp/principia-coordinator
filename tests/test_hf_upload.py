"""hf_upload: the placeholder token for a cloud proxy that injects the HF key."""


def test_hf_env_placeholder_only_when_proxy_injects(
    monkeypatch, tmp_path
) -> None:  # 31 Dec: cloud proxy-injected key
    from principia import hf_upload

    monkeypatch.delenv("HF_TOKEN", raising=False)
    monkeypatch.setattr(hf_upload.Path, "home", staticmethod(lambda: tmp_path))
    monkeypatch.setattr(hf_upload, "proxy_injects_token", lambda: True)
    env = hf_upload.hf_env()
    assert env is not None and env["HF_TOKEN"] == hf_upload.PROXY_PLACEHOLDER
    monkeypatch.setattr(hf_upload, "proxy_injects_token", lambda: False)
    assert hf_upload.hf_env() is None
    monkeypatch.setenv("HF_TOKEN", "x")
    monkeypatch.setattr(hf_upload, "proxy_injects_token", lambda: True)
    assert hf_upload.hf_env() is None  # a configured token always wins
