import FieldMass036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

open P036OriginalTargetDensity P043ChannelMeasureTransport P043NativeChannelCores
open Geometry.GG37 P039OriginalChannelDensity
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "E" => D.atlas.Model
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

open NativeCompactCore
local notation "Alt" => fun j => NativeAlternating D.atlas.dimension 2 (D.colour j)
local notation "aT" => D.alternating2.toNativeLinearTransport
local notation "K₂" => Core D.atlas (Alt) (aT)

def plus_phys (i : D.atlas.Chart) (z : E) : (Alt) i →L[ℝ] (Alt) i :=
  Real.sqrt 2 • ((1/2:ℝ) • (ContinuousLinearMap.id ℝ _ + D.hodge.star i z))

theorem plus_value (i : D.atlas.Chart) (z : E) (v : (Alt) i) :
    plus_phys D i z v = Real.sqrt 2 • ((1/2:ℝ) • (v + D.hodge.star i z v)) := rfl

def mask_phys (s : ↥(K₂)) (i : D.atlas.Chart) (z : E) : (Alt) i := plus_phys D i z (s.val i z)
theorem mask_core (s : ↥(K₂)) : mask_phys D s ∈ (K₂) := by
  obtain ⟨hs,⟨hd,ha⟩,⟨K,hK,h0⟩,ho⟩ := s.property
  refine ⟨?_,⟨?_,?_⟩,⟨K,hK,?_⟩,?_⟩
  · intro j
    have h : ContDiffOn ℝ ∞ (s.val j) (U j) := hs j
    have h0 : ContDiffOn ℝ ∞ (fun _ : E => Real.sqrt 2) (U j) := contDiffOn_const
    have h1 : ContDiffOn ℝ ∞ (fun _ : E => (1/2 : ℝ)) (U j) := contDiffOn_const
    exact h0.smul (h1.smul (h.add ((D.hodge.smooth j).clm_apply h)))
  · intro j l z hz
    change plus_phys D j _ (s.val j _) = D.alternating2.deck j l z (plus_phys D j z (s.val j z))
    have he : s.val j (D.atlas.deck j l z) = D.alternating2.deck j l z (s.val j z) := hd j l z hz
    rw [he,plus_value,plus_value,D.hodgeLaws.deck j l z hz,map_smul,map_smul,map_add]
  · intro a z hz
    change plus_phys D _ _ (s.val _ _) = D.alternating2.overlap a z (plus_phys D _ _ (s.val _ _))
    have he : s.val (D.atlas.targetChart a) (D.atlas.arrow a z) =
        D.alternating2.overlap a z (s.val (D.atlas.sourceChart a) z) := ha a z hz
    rw [he,plus_value,plus_value,D.hodgeLaws.overlap a z hz,map_smul,map_smul,map_add]
  · intro j z hz h
    unfold mask_phys
    rw [h0 j z hz h,map_zero]
  · intro j z hz
    unfold mask_phys
    rw [ho j z hz,map_zero]

def send_phys : ↥(K₂) →ₗ[ℝ] D.TargetCore where
  toFun s := (0, ⟨⟨_,mask_core D s⟩,by
    intro i z hz
    change D.hodge.star i z (mask_phys D s i z) = mask_phys D s i z
    rw [mask_phys,plus_value,map_smul,map_smul,map_add,D.hodge.involution i z hz,add_comm]⟩)
  map_add' s t := by
    refine Prod.ext (zero_add _).symm (Subtype.ext (Subtype.ext ?_))
    funext i z
    exact (plus_phys D i z).map_add (s.val i z) (t.val i z)
  map_smul' r s := by
    refine Prod.ext (smul_zero r).symm (Subtype.ext (Subtype.ext ?_))
    funext i z
    exact (plus_phys D i z).map_smul r (s.val i z)

theorem send_value (s : ↥(K₂)) (i : D.atlas.Chart) (z : E) :
    targetField D (send_phys D s) i z = (0,plus_phys D i z (s.val i z)) := rfl

#print axioms plus_phys
#print axioms plus_value
#print axioms mask_phys
#print axioms mask_core
#print axioms send_phys
#print axioms send_value
end Knot036.Tail
end
