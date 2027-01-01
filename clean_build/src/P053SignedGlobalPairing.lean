import P053SignedGlobalJets
import P037AuxiliaryTensorReadout
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Target

/-! The original GG26 signed global compact core has invariant full finite
covariant-jet scalar pairing. This uses the already proved physical metric
isometry and coefficient metric action, including every tensor slot. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 3
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open P037NativeAtlas NativeFiniteJets NativeTargetJets
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  (base : ZMod n → Diffeomorph I I M M ∞)
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))

local notation "A" => ofDiffeomorphicCover I C covers
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "R" q => nativeOrdered x d S hS hAb anchor A q
local notation "Ra" q => nativeAlternating x d S hS hAb anchor A q
local notation "Conn" => P053.SignedGlobalJets.connection A g V
local notation "Physical" q => physicalCore x d S hS hAb anchor D26 I C covers base q

def physicalOrderedReadout (q : ℕ) : (Physical q) →ₗ[ℝ]
    NativeCompactCore.Core A (fun i => NativeOrdered m q (nativeFibres x d S hS hAb anchor A i))
      (R q).toNativeLinearTransport :=
  (alternatingCoreToOrdered (Ra q) (R q)).comp (Physical q).subtype

variable (metric : ∀ k i j z, z ∈ (globalDeckChange I C base k i j).source →
  ∀ v w, g.tensor j (globalDeckChange I C base k i j z)
    (fderiv ℝ (globalDeckChange I C base k i j) z v)
    (fderiv ℝ (globalDeckChange I C base k i j) z w) = g.tensor i z v w)

include metric

theorem physicalNativeJetPairing_globalDeck (q jorder : ℕ) (s t : Physical q)
    (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z ∈ (globalDeckChange I C base k i j).source) :
    nativeJetPairing Conn g
      (physicalOrderedReadout x d S hS hAb anchor D26 I C covers base q s)
      (physicalOrderedReadout x d S hS hAb anchor D26 I C covers base q t)
      jorder j (globalDeckChange I C base k i j z) =
    nativeJetPairing Conn g
      (physicalOrderedReadout x d S hS hAb anchor D26 I C covers base q s)
      (physicalOrderedReadout x d S hS hAb anchor D26 I C covers base q t)
      jorder i z := by
  let D := globalDeckChange I C base k i j
  apply P053.SignedGlobalJets.pairing_isometry A g V i j D.source D.open_source
    (fun y hy => globalDeckChange_source I C base k i j y hy) D
    D.contMDiffOn_toFun.contDiffOn
    (fun y hy => globalDeckChange_target I C base k i j y hy)
    (metric k i j) (signedTransport x d S hS hAb anchor D26 k)
    B (R q) (signedTransport_metric x d S hS hAb anchor D26 k) _ _
    ?_ ?_ jorder z hz
  · intro y hy a
    exact globalSigned_all_slots x d S hS hAb anchor D26 I C covers base q
      s.val s.property k i j y hy a
  · intro y hy a
    exact globalSigned_all_slots x d S hS hAb anchor D26 I C covers base q
      t.val t.property k i j y hy a

theorem physicalScalarPairing_globalDeck (q jorder : ℕ) (s t : Physical q)
    (c : ℝ) (F : M → ℝ)
    (hF : ∀ i z, z ∈ (C i).target → F ((C i).symm z) =
      c * nativeJetPairing Conn g
        (physicalOrderedReadout x d S hS hAb anchor D26 I C covers base q s)
        (physicalOrderedReadout x d S hS hAb anchor D26 I C covers base q t) jorder i z)
    (k : ZMod n) (p : M) : F (base k p) = F p := by
  obtain ⟨i,hi⟩ := covers p
  obtain ⟨j,hj⟩ := covers (base k p)
  let z := C i p
  let D := globalDeckChange I C base k i j
  have hzi : z ∈ (C i).target := (C i).map_source hi
  have hzi' : (C i).symm z = p := (C i).left_inv hi
  have hz : z ∈ D.source := by
    refine ⟨⟨hzi,?_⟩,?_⟩
    · exact Set.mem_univ _
    · change base k ((C i).symm z) ∈ (C j).source
      rw [hzi']
      exact hj
  have hDz : D z = C j (base k p) := by
    change C j (base k ((C i).symm z)) = _
    rw [hzi']
  have hDj : D z ∈ (C j).target := globalDeckChange_target I C base k i j z hz
  have hpj : (C j).symm (D z) = base k p := by
    rw [hDz]
    exact (C j).left_inv hj
  exact ((congrArg F hpj).symm.trans (hF j (D z) hDj)).trans
    ((congrArg (fun value : ℝ => c * value)
      (physicalNativeJetPairing_globalDeck x d S hS hAb anchor D26 I C covers base g metric
        q jorder s t k i j z hz)).trans ((hF i z hzi).symm.trans (congrArg F hzi')))

#print axioms physicalNativeJetPairing_globalDeck
#print axioms physicalScalarPairing_globalDeck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
