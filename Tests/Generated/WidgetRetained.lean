import Togepi
import Tests.Generated.WidgetHistory
open Lean (toJson fromJson?)
open Togepi

namespace Tests.Generated.WidgetRetained

def retained : List Retained := [
  ⟨⟨"example.com", "v1", "Widget"⟩, "1.0.0", fun json => toJson <$> (fromJson? json : Except String (Tests.Generated.«1.0.0».V1.Widget default))⟩,
  ⟨⟨"example.com", "v2beta1", "Widget"⟩, "1.0.0", fun json => toJson <$> (fromJson? json : Except String (Tests.Generated.«1.0.0».V2beta1.Widget default))⟩]

end Tests.Generated.WidgetRetained
