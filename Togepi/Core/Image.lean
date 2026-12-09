module

@[expose] public section

namespace Togepi

structure Image where
  repository : String
  tag : String
  digest : String
  deriving DecidableEq, Repr

def Image.reference (image : Image) : String := s!"{image.repository}:{image.tag}@{image.digest}"

instance : ToString Image := ⟨Image.reference⟩
instance : Coe Image String := ⟨Image.reference⟩

end Togepi
