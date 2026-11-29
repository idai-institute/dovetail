"""The Dovetail library: entries (properties, proofs, primitives, request templates), their
machine checks and human reviews, the template renderer, and the MCP/REST servers."""
from .catalog import CatalogEntry, CatalogError, load_catalog
from .properties import PROPERTIES, Property, properties
from .render import DEFAULT_LIBRARY_ID, Instantiation, RenderError, instantiate, validate_params
from .server import build_server, trusted_package_sha256, verify_library_trust

__all__ = ["CatalogEntry", "CatalogError", "DEFAULT_LIBRARY_ID", "Instantiation", "PROPERTIES",
           "Property", "RenderError", "build_server", "instantiate", "load_catalog", "properties",
           "trusted_package_sha256", "validate_params", "verify_library_trust"]
