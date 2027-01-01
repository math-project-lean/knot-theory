import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02JetArrowAndEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Set
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace I13OriginalCovariantCore
open NativeCompactCore NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M} (L : NativeAtlasLaws A)
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
variable {B : NativeAdjointData A V} (BL : NativeAdjointLaws A L V B)

theorem deckArrow_derivative (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    A.derivative (L.deckArrow i g) x = A.deckDerivative i g x := by
  have ha : x ∈ A.arrowDomain (L.deckArrow i g) := by
    simpa only [L.deckArrow_domain] using hx
  have hg : A.arrow (L.deckArrow i g) =ᶠ[𝓝 x] A.deck i g := by
    filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
    exact L.deckArrow_apply i g y hy
  apply DFunLike.ext
  intro z
  change (A.derivative (L.deckArrow i g) x).toContinuousLinearMap z =
    (A.deckDerivative i g x).toContinuousLinearMap z
  rw [A.derivative_eq _ _ ha, A.deckDerivative_eq _ _ _ hx]
  rw [fderivWithin_of_isOpen (A.arrowDomain_open _) ha,
    fderivWithin_of_isOpen (A.domain_open i) hx]
  exact congrArg (fun (d : A.Model →L[ℝ] A.Model) => d z) hg.fderiv_eq

private theorem fibreCast_ordered {r : ℕ} (f : JetFamily (A:=A) (V:=V) r)
    {i j : A.Chart} (h : i=j) (x : A.Model) (z : Fin r → A.Model) :
    nativeFibreCast V h (f i x z) = f j x z := by
  cases h
  rfl

private theorem fibreCast_comp {i j : A.Chart} (h : i=j) (z : V i) :
    nativeFibreCast V h.symm (nativeFibreCast V h z) = z := by
  cases h
  rfl

include L BL in
/-- Deck naturality is derived from the actual deck arrow, its literal
derivative, and the original adjoint deck identification. -/
theorem actualArrow_implies_deck {r : ℕ}
    (f : JetFamily (A:=A) (V:=V) r) (hf : ActualJetArrowLaw B f)
    (i : A.Chart) (g : ZMod (A.order i)) (x : A.Model)
    (hx : x ∈ A.domain i) (z : Fin r → A.Model) :
    f i (A.deck i g x) (fun k => A.deckDerivative i g x (z k)) =
      B.deck i g (f i x z) := by
  have ha : x ∈ A.arrowDomain (L.deckArrow i g) := by
    simpa only [L.deckArrow_domain] using hx
  have hh := congrArg (nativeFibreCast V (L.deckArrow_target i g))
    (hf (L.deckArrow i g) x ha z)
  rw [fibreCast_ordered f (L.deckArrow_target i g)] at hh
  rw [L.deckArrow_apply i g x hx, deckArrow_derivative L i g x hx] at hh
  have hsource : f (A.sourceChart (L.deckArrow i g)) x z =
      nativeFibreCast V (L.deckArrow_source i g).symm (f i x z) := by
    exact (fibreCast_ordered f (L.deckArrow_source i g).symm x z).symm
  rw [hsource, BL.deck i g x hx] at hh
  simpa only [fibreCast_comp] using hh

variable (C : LocalConnectionCoefficients A V)
variable (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
variable (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
variable (hCov : ActualFirstCovariantArrowLaw B C)
variable {q : ℕ} (Rq : NativeOrderedTensorData A V B q)
variable (Rn : NativeOrderedTensorData A V B (q+1))
local notation "K" => Core A (fun i => NativeOrdered A.dimension q (V i)) Rq.toNativeLinearTransport

def firstCovariantFamily (s : K) (i : A.Chart) (x : A.Model) :
    NativeOrdered A.dimension (q+1) (V i) := by
  classical
  exact if x ∈ A.domain i then orderedCovariantTensor C i (s.val i) x else 0

@[simp] theorem firstCovariantFamily_on (s : K) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) :
    firstCovariantFamily (C := C) (Rq := Rq) s i x = orderedCovariantTensor C i (s.val i) x := by
  simp only [firstCovariantFamily, if_pos hx]

include hA hΓ in
theorem firstCovariantFamily_smooth (s : K) :
    Smooth A (fun i => NativeOrdered A.dimension (q+1) (V i))
      (firstCovariantFamily (C := C) (Rq := Rq) s) := by
  intro i
  apply (orderedCovariantTensor_smooth C i (s.val i) (A.domain i)
    (A.domain_open i) (core_smooth s i) (hA i) (hΓ i)).congr
  intro x hx
  exact firstCovariantFamily_on (C := C) (Rq := Rq) s i x hx

include L BL hA hΓ hCov in
theorem firstCovariantFamily_compatible (s : K) :
    Compatible A (fun i => NativeOrdered A.dimension (q+1) (V i))
      Rn.toNativeLinearTransport (firstCovariantFamily (C := C) (Rq := Rq) s) := by
  have hf : ActualJetArrowLaw B (fun i => orderedCovariantTensor C i (s.val i)) :=
    orderedJets_follow_actual_first_arrow B C hA hΓ hCov s 1
  constructor
  · intro i g x hx
    rw [firstCovariantFamily_on (C := C) (Rq := Rq) s i _ (A.deck_mem i g x hx),
      firstCovariantFamily_on (C := C) (Rq := Rq) s i x hx]
    ext z
    rw [Rn.deck_apply i g x hx]
    have h := actualArrow_implies_deck L BL _ hf i g x hx
      (fun k => (A.deckDerivative i g x).symm (z k))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  · intro a x hx
    rw [firstCovariantFamily_on (C := C) (Rq := Rq) s _ _ (A.arrow_mem a x hx),
      firstCovariantFamily_on (C := C) (Rq := Rq) s _ x (A.arrowDomain_subset a hx)]
    ext z
    rw [Rn.overlap_apply a x hx]
    have h := hf a x hx (fun k => (A.derivative a x).symm (z k))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

include hA hΓ in
theorem firstCovariantFamily_compactSupport (s : K) :
    CompactlySupported A (fun i => NativeOrdered A.dimension (q+1) (V i))
      (firstCovariantFamily (C := C) (Rq := Rq) s) := by
  obtain ⟨S,hS,hSjet⟩ := orderedCovariantTensorJet_common_compactSupport C s hA hΓ
  refine ⟨S,hS,?_⟩
  intro i x hx hp
  rw [firstCovariantFamily_on (C := C) (Rq := Rq) s i x hx]
  exact hSjet 1 i x hx hp

/-- The literal full-chart covariant first derivative as an actual compact
core. No compatibility or compact-support conclusion is an input field. -/
def firstCovariantCore (s : K) :
    Core A (fun i => NativeOrdered A.dimension (q+1) (V i)) Rn.toNativeLinearTransport :=
  ⟨firstCovariantFamily (C := C) (Rq := Rq) s,
    firstCovariantFamily_smooth (C := C) (hA := hA) (hΓ := hΓ) (Rq := Rq) s,
    firstCovariantFamily_compatible (L := L) (BL := BL) (C := C) (hA := hA) (hΓ := hΓ) (hCov := hCov) (Rq := Rq) (Rn := Rn) s,
    firstCovariantFamily_compactSupport (C := C) (hA := hA) (hΓ := hΓ) (Rq := Rq) s,
    by intro i x hx; simp only [firstCovariantFamily, if_neg hx]⟩

@[simp] theorem firstCovariantCore_read (s : K) (i : A.Chart)
    (x : A.Model) (hx : x ∈ A.domain i) :
    (firstCovariantCore (L := L) (BL := BL) (C := C) (hA := hA) (hΓ := hΓ) (hCov := hCov) (Rq := Rq) (Rn := Rn) s).val i x =
      orderedCovariantTensor C i (s.val i) x :=
  firstCovariantFamily_on (C := C) (Rq := Rq) s i x hx

def firstCovariantLinear : K →ₗ[ℝ]
    Core A (fun i => NativeOrdered A.dimension (q+1) (V i)) Rn.toNativeLinearTransport where
  toFun := firstCovariantCore (L := L) (BL := BL) (C := C) (hA := hA)
    (hΓ := hΓ) (hCov := hCov) (Rq := Rq) (Rn := Rn)
  map_add' s t := by
    apply NativeCompactCore.ext_on
    intro i x hx
    change (firstCovariantCore (L := L) (BL := BL) (C := C) (hA := hA)
      (hΓ := hΓ) (hCov := hCov) (Rq := Rq) (Rn := Rn) (s+t)).val i x =
      (firstCovariantCore (L := L) (BL := BL) (C := C) (hA := hA)
      (hΓ := hΓ) (hCov := hCov) (Rq := Rq) (Rn := Rn) s).val i x +
      (firstCovariantCore (L := L) (BL := BL) (C := C) (hA := hA)
      (hΓ := hΓ) (hCov := hCov) (Rq := Rq) (Rn := Rn) t).val i x
    simp only [firstCovariantCore, firstCovariantFamily, if_pos hx]
    exact orderedCovariantTensorJet_add C s t hA hΓ 1 i x hx
  map_smul' c s := by
    apply NativeCompactCore.ext_on
    intro i x hx
    change (firstCovariantCore (L := L) (BL := BL) (C := C) (hA := hA)
      (hΓ := hΓ) (hCov := hCov) (Rq := Rq) (Rn := Rn) (c • s)).val i x =
      c • (firstCovariantCore (L := L) (BL := BL) (C := C) (hA := hA)
      (hΓ := hΓ) (hCov := hCov) (Rq := Rq) (Rn := Rn) s).val i x
    simp only [firstCovariantCore, firstCovariantFamily, if_pos hx]
    exact orderedCovariantTensorJet_smul C s hA hΓ c 1 i x hx

#print axioms firstCovariantCore
#print axioms firstCovariantLinear
end I13OriginalCovariantCore
end KnotHolonomy.ContractRevision20261117.SourceForward0306
