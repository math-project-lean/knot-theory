import KnotHolonomy.ContractRevision20261030.ActualAllFiniteLocalSmoothRepresentative
import HarmonicLow036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261029
open ActualCoulombCoefficientLocalization
open ActualVariableCoulombWeakGain
open ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261030
open ActualAllFiniteLocalSmoothRepresentative
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation

def representedHere (U : Set Plane) (v : LocalL2) (g : Plane → Fibre) : Prop :=
  ContDiffOn ℝ ∞ g U ∧ (v : Plane → Fibre) =ᵐ[volume.restrict U] g

theorem assemble_local {U : Set Plane} (v : LocalL2)
    (h : ∀ j c, ∃ u : Plane → ℝ, ContDiffOn ℝ ∞ u U ∧
      localRows v c j =ᵐ[volume.restrict U] u) :
    ∃ g : Plane → Fibre, representedHere U v g := by
  choose y hy hey using h
  let B := EuclideanSpace.basisFun (Fin 12) ℝ
  let g := fun z => ∑ i : Fin 12, y (pack.symm i).1 (pack.symm i).2 z • B i
  refine ⟨g,(ContDiffOn.sum (fun i _ => (hy _ _).smul contDiffOn_const)),?_⟩
  have he : ∀ᵐ z ∂(volume.restrict U), ∀ j c, localRows v c j z = y j c z :=
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun c => hey j c))
  filter_upwards [he] with z hz
  have eq (i : Fin 12) : y (pack.symm i).1 (pack.symm i).2 z = B.repr (v z) i := by
    obtain ⟨⟨j,c⟩,rfl⟩ := pack.surjective i
    rw [Equiv.symm_apply_apply,← hz]
    rfl
  dsimp only [g]
  simp_rw [eq]
  exact (B.sum_repr (v z)).symm

theorem sob_represent {U : Set Plane} (v : LocalL2)
    (h : ∀ z ∈ U, ∀ k : ℕ, ∃ Q, IsOpen Q ∧ z ∈ Q ∧ Q ⊆ U ∧
       ∀ j c, nativeLocalFourierSobolev Q (localRows v c j) k) :
    ∃ g : Plane → Fibre, representedHere U v g := by
  apply assemble_local
  intro j c
  apply actualLocalFourier_allFinite_exists_smooth
  intro y hy k
  obtain ⟨Q,hq,hyq,huq,hk⟩ := h y hy (2*k+3)
  refine ⟨Q,hq,hyq,huq,?_⟩
  simpa using hk j c

theorem rep_unique {U : Set Plane} (hu : IsOpen U) {v : LocalL2} {g f : Plane → Fibre}
    (h : representedHere U v g) (k : representedHere U v f) : EqOn g f U :=
  Measure.eqOn_of_ae_eq (h.2.symm.trans k.2) h.1.continuousOn k.1.continuousOn (by rw [hu.interior_eq]; exact subset_closure)

#print axioms representedHere
#print axioms assemble_local
#print axioms sob_represent
#print axioms rep_unique
end Knot036.Harmonic
end
