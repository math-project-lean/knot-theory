import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import RawTest036
import RawSquare036
import ClosedCoreDiagonal
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open TE03.PureAW TE03.OriginalSurface TE05 TE06 TE08
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P040Sigma P040SigmaCup
open scoped TensorProduct
universe u
attribute [local implicit_reducible] OriginalRationalCocycle SigmaTop SurfaceProduct
local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩
local instance (D : SSet.{0}) (r : ℕ) : Zero (SC20Actual.Cochain D r) :=
  ⟨(0 : (D.chainComplex SC20Actual.rationalCoeff).X r ⟶ ModuleCat.of ℚ ℂ)⟩



open TE02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "P₀" => SurfaceProduct x d n S

local notation "cr" => originalRawCrossFunctional (Σ₀) (Σ₀)


theorem trace_induct
    (P : RF (P₀) 2 → Prop)
    (hz : P 0)
    (ha : ∀ F G, P F → P G → P (F+G))
    (hc : ∀ F G, OriginalCohomologous (P₀) 2 F G → P F → P G)
    (h20 : ∀ (a : RF (Σ₀) 2) (b : RF (Σ₀) 0), OriginalRationalCocycle (Σ₀) 2 a →
      OriginalRationalCocycle (Σ₀) 0 b → P ((cr) 2 0 a b))
    (h11 : ∀ (a : RF (Σ₀) 1) (b : RF (Σ₀) 1), OriginalRationalCocycle (Σ₀) 1 a →
      OriginalRationalCocycle (Σ₀) 1 b → P ((cr) 1 1 a b))
    (h02 : ∀ (a : RF (Σ₀) 0) (b : RF (Σ₀) 2), OriginalRationalCocycle (Σ₀) 0 a →
      OriginalRationalCocycle (Σ₀) 2 b → P ((cr) 0 2 a b))
    (F : RF (P₀) 2) (hF : OriginalRationalCocycle (P₀) 2 F) : P F := by
  let Q : actualOrdinaryCohomology (P₀) 2 → Prop :=
    fun u => ∃ (g : RF (P₀) 2) (hg : OriginalRationalCocycle (P₀) 2 g), repr_two (P₀) g hg = u ∧ P g
  suffices ht : Q (repr_two (P₀) F hF) by
    obtain ⟨g,hg,h,hp⟩ := ht
    exact hc g F (class_equivalence (P₀) g F hg hF h) hp
  refine pure_induction x d n S Q ⟨0,cy_zero (P₀),repr_zero (P₀),hz⟩ ?_ ?_ ?_ ?_ _
  · rintro _ _ ⟨g,hg,rfl,h₁⟩ ⟨f,hf,rfl,h₂⟩
    exact ⟨g+f,cy_plus _ g f hg hf,repr_plus _ g f hg hf,ha _ _ h₁ h₂⟩
  · intro a b hu hv
    exact ⟨(cr) 2 0 a b,originalRawCross_is_cocycle _ _ _ _ a b hu hv,rfl,h20 a b hu hv⟩
  · intro a b hu hv
    exact ⟨(cr) 1 1 a b,originalRawCross_is_cocycle _ _ _ _ a b hu hv,rfl,h11 a b hu hv⟩
  · intro a b hu hv
    exact ⟨(cr) 0 2 a b,originalRawCross_is_cocycle _ _ _ _ a b hu hv,rfl,h02 a b hu hv⟩
#print axioms trace_induct
end Knot036.Two
end
