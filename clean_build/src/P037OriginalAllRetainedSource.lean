import P037OriginalSourceCanonicalField

/-! The complete retained original SOURCE summand, containing normal and
ordinary charts but neither cap summand. Restriction to the normal subfamily
is literal, and generic source-only extension applies to the complete family. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
open Geometry.GG02 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : TopologicalSpace
      (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

/-- Exactly the retained summand of the genuine original normalized chart
family. This includes retained normal and retained ordinary charts only. -/
abbrev AllRetainedIndex :=
  {i : Normalized809Index x d n S // ∃ r, i = Sum.inr (Sum.inr r)}

def allRetainedIndex (i : AllRetainedIndex x d n S) : Normalized809Index x d n S := i.val

def normalIntoAllRetained (i : RetainedIndex x d n S) : AllRetainedIndex x d n S :=
  ⟨retainedIndex x d n S i, .intro (.inl i) rfl⟩

theorem normalIntoAllRetained_read (i : RetainedIndex x d n S) :
    allRetainedIndex x d n S (normalIntoAllRetained x d n S i) = retainedIndex x d n S i := rfl

abbrev AllRetainedSourceSection (hn : 0<n) (β : ℝ) (D : Family x d n S hn β) :=
  SourceSection x d n S hn β D (AllRetainedIndex x d n S) (allRetainedIndex x d n S)

variable {x d n S} {hn : 0<n} {β : ℝ} {D : Family x d n S hn β}
  {I : Type v} {index : I → Normalized809Index x d n S}

/-- Restrict an original native section to a source subfamily. No values
or compatibility outside the original supplied source family are added. -/
def restrictSource (s : SourceSection x d n S hn β D I index)
    {J : Type*} (f : J → I) : SourceSection x d n S hn β D J (index ∘ f) where
  scalar j := s.scalar (f j)
  one j := s.one (f j)
  two j := s.two (f j)
  scalar_compatible i j A y hy := s.scalar_compatible (f i) (f j) A y hy
  one_compatible i j A y hy v := s.one_compatible (f i) (f j) A y hy v
  two_compatible i j A y hy v := s.two_compatible (f i) (f j) A y hy v

def allRetained_restrict_normal (s : AllRetainedSourceSection x d n S hn β D) :
    RetainedSourceSection x d n S hn β D :=
  restrictSource s (normalIntoAllRetained x d n S)

theorem allRetained_restrict_normal_scalar (s : AllRetainedSourceSection x d n S hn β D)
    (j : RetainedIndex x d n S) (y : E4) :
    (allRetained_restrict_normal s).scalar j y = s.scalar (normalIntoAllRetained x d n S j) y := rfl

theorem allRetained_restrict_normal_one (s : AllRetainedSourceSection x d n S hn β D)
    (j : RetainedIndex x d n S) (y v : E4) :
    (allRetained_restrict_normal s).one j y v = s.one (normalIntoAllRetained x d n S j) y v := rfl

theorem allRetained_restrict_normal_two (s : AllRetainedSourceSection x d n S hn β D)
    (j : RetainedIndex x d n S) (y : E4) (v : Fin 2 → E4) :
    (allRetained_restrict_normal s).two j y v = s.two (normalIntoAllRetained x d n S j) y v := rfl

#print axioms allRetainedIndex
#print axioms normalIntoAllRetained_read
#print axioms restrictSource
#print axioms allRetained_restrict_normal
#print axioms allRetained_restrict_normal_scalar
#print axioms allRetained_restrict_normal_one
#print axioms allRetained_restrict_normal_two
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
