"""Exchange tunables: deadlines, agreement length, payload caps and the sweeper period."""
from __future__ import annotations

from pydantic import BaseModel, ConfigDict, PositiveFloat, PositiveInt


class ExchangeSettings(BaseModel):
    model_config = ConfigDict(extra="forbid")

    provider_respond_days: PositiveFloat = 3
    client_respond_days: PositiveFloat = 2
    review_max_days: PositiveFloat = 7
    max_agreement_days: PositiveFloat = 366
    max_respond_days: PositiveFloat = 365
    max_payload_bytes: PositiveInt = 1 << 20
    max_text_bytes: PositiveInt = 64 << 10
    sweep_interval_s: PositiveFloat = 60
    wait_cap_s: PositiveFloat = 50
