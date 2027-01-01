import P053E29AuxiliaryGeometry
import P053ProductTranslatedTensorEnergy
import P053E29GenuineNormSpec

/-! A symmetry of a genuine finite-deck cover, recorded by reindexing
its local trivializations. All coordinate germs are left unchanged. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037NativeAtlas NativeCompactCore
universe u v w r

variable {n : ℕ} [NeZero n]
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {m : ℕ} {ι : Type v}
  {C : ι → PartialDiffeomorph I 𝓘(ℝ, NativeE m) M (NativeE m) ∞}
  {base : ZMod n → Diffeomorph I I M M ∞}

structure Move (C : ι → PartialDiffeomorph I 𝓘(ℝ, NativeE m) M (NativeE m) ∞)
    (base : ZMod n → Diffeomorph I I M M ∞) where
  h : M ≃ₜ M
  r : ι → ι
  source : ∀ i y, h y ∈ (C (r i)).source ↔ y ∈ (C i).source
  target : ∀ i, (C (r i)).target = (C i).target
  chart : ∀ i y, C (r i) (h y) = C i y
  proj : ∀ i z, (C (r i)).symm z = h ((C i).symm z)
  comm : ∀ k y, base k (h y) = h (base k y)

namespace Move
variable (L : Move C base)
include L

theorem overlap_source (i j : ι) :
    (overlap I C (L.r i) (L.r j)).source = (overlap I C i j).source := by
  ext z
  change (z ∈ (C (L.r i)).target ∧ (C (L.r i)).symm z ∈ (C (L.r j)).source) ↔
    (z ∈ (C i).target ∧ (C i).symm z ∈ (C j).source)
  rw [L.target,L.proj,L.source]

theorem overlap_eq (i j : ι) :
    (fun z => overlap I C (L.r i) (L.r j) z) = fun z => overlap I C i j z := by
  funext z
  change C (L.r j) ((C (L.r i)).symm z) = C j ((C i).symm z)
  rw [L.proj,L.chart]

theorem signed_source (k : ZMod n) (i j : ι) :
    (globalDeckChange I C base k (L.r i) (L.r j)).source =
      (globalDeckChange I C base k i j).source := by
  ext z
  change ((z ∈ (C (L.r i)).target ∧ (C (L.r i)).symm z ∈ (univ : Set M)) ∧
    base k ((C (L.r i)).symm z) ∈ (C (L.r j)).source) ↔
    ((z ∈ (C i).target ∧ (C i).symm z ∈ (univ : Set M)) ∧ base k ((C i).symm z) ∈ (C j).source)
  simp only [L.target,L.proj,L.comm,L.source,mem_univ]

theorem signed_eq (k : ZMod n) (i j : ι) :
    (fun z => globalDeckChange I C base k (L.r i) (L.r j) z) =
      fun z => globalDeckChange I C base k i j z := by
  funext z
  change C (L.r j) (base k ((C (L.r i)).symm z)) = C j (base k ((C i).symm z))
  rw [L.proj,L.comm,L.chart]

variable (cov : ∀ p : M, ∃ i, p ∈ (C i).source)
local notation "A" => ofDiffeomorphicCover I C cov

theorem overlap_derivative (i j : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) :
    (A).derivative (L.r i,L.r j) z = (A).derivative (i,j) z := by
  have hz' : z ∈ (overlap I C (L.r i) (L.r j)).source := by rw [L.overlap_source]; exact hz
  have h₁ := (A).derivative_eq (L.r i,L.r j) z hz'
  have h₂ := (A).derivative_eq (i,j) z hz
  have ht : (A).arrow (L.r i,L.r j) = (A).arrow (i,j) := L.overlap_eq i j
  have ha : (A).arrowDomain (L.r i,L.r j) = (A).arrowDomain (i,j) := L.overlap_source i j
  rw [ht,ha] at h₁
  exact ContinuousLinearEquiv.ext (funext fun v =>
    DFunLike.congr_fun (h₁.trans h₂.symm) v)

#print axioms overlap_source
#print axioms overlap_eq
#print axioms signed_source
#print axioms signed_eq
#print axioms overlap_derivative
end Move
end Knot036.Atlas
end
