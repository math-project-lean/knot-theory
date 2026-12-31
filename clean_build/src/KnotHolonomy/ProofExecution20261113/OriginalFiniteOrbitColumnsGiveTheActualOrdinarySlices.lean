import KnotHolonomy.ProofExecution20261113.OriginalTwoFiniteCoversExcludeAnIsolatedBoundaryRay
import KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindowSaturation
import KnotHolonomy.ProofExecution20261113.OriginalOneSignedTestRecoversTheIndexAndScalarRows
import KnotHolonomy.ProofExecution20261113.OriginalAllAdditionalSmoothColumnsKeepTheSameOrdinaryIndexAndMixedSurjectivity
import KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000000

open Set Function Filter WithLp
open scoped Topology ContDiff BigOperators InnerProductSpace
open Topology TopologicalSpace
open scoped NNReal
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113

open KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindowSaturation
open KnotHolonomy.ProofExecution20261113.OriginalAllAdditionalSmoothColumnsKeepTheSameOrdinaryIndexAndMixedSurjectivity
open KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints
open private saturated_has_zero_scalar from KnotHolonomy.ProofExecution20261113.OriginalOneSignedTestRecoversTheIndexAndScalarRows
open private Patch Covers ordinary_patch from KnotHolonomy.ProofExecution20261113.OriginalTwoFiniteCoversExcludeAnIsolatedBoundaryRay

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteOrbitColumnsGiveTheActualOrdinarySlices

universe u

section
variable {X Y V Q : Type u}
 [NormedAddCommGroup X] [InnerProductSpace ℝ X]
 [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
 [NormedAddCommGroup V] [InnerProductSpace ℝ V]
 [TopologicalSpace Q]

/-- This condition concerns only the values that the finite perturbation
    actually uses. The target action need not be bounded or preserve the
    entire scalar kernel. -/
private def Dir (proj : X → Q) (M : Set Q) (b : Q) (q : Y →L[ℝ] V)
    (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y) : Set (X → Y) :=
    {c | (∀ x, q (c x) = 0) ∧ (∀ F, Ad F → ∀ x, c (F x) = A F (c x)) ∧
      (∃ U : Set Q, IsOpen U ∧ b ∈ U ∧ ∀ x, proj x ∈ U → c x = 0) ∧
      ∃ Ω : Set X, IsOpen Ω ∧ proj ⁻¹' M ⊆ Ω ∧ ContDiffOn ℝ ∞ c Ω}

private def labels (proj : X → Q) (M : Set Q) (b : Q) (q : Y →L[ℝ] V)
    (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y)
    (π₀ : Y →L[ℝ] q.ker) (F : X → Y)
    (n : ℕ) (H : Fin n → ↥(Dir proj M b q Ad A)) (m : Q) (p : Perturbation) : Prop :=
    ∃ x, proj x = m ∧ π₀ (F x) + ∑ j : Fin n, p j.val • π₀ ((H j).val x) = 0

private theorem finite_saturation
    (proj : X → Q) (M : Set Q) (b : Q) (q : Y →L[ℝ] V)
    (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y)
    (π₀ : Y →L[ℝ] q.ker) (F : X → Y)
    (hsurj : Function.Surjective proj)
    (hmove : ∀ x y, proj x = proj y → ∃ L, Ad L ∧ L x = y)
    (hM : ∀ x, π₀ (F x) = 0 ↔ proj x ∈ M)
    (htransport : ∀ (k : ℕ) (c : Fin k → X → Y),
      (∀ j x, q (c j x) = 0) →
      (∀ j L, Ad L → ∀ x, c j (L x) = A L (c j x)) →
      ∀ r : Fin k → ℝ,
      let z := fun x => π₀ (F x) + ∑ j, r j • π₀ (c j x);
      ∀ L, Ad L → ∀ x, (z (L x)).val = A L (z x).val ∧
        (z (L x) = 0 ↔ z x = 0)) :
    let Z := labels proj M b q Ad A π₀ F;
    (∀ n H m, Z n H m 0 ↔ m ∈ M) ∧
    (∀ n H, ∃ U : Set Q, IsOpen U ∧ b ∈ U ∧ ∀ m ∈ U, ∀ p, Z n H m p ↔ m ∈ M) ∧
    ∀ n H x p, Z n H (proj x) p ↔
      π₀ (F x) + ∑ j : Fin n, p j.val • π₀ ((H j).val x) = 0 := by
  intro Z
  have hrep (n : ℕ) (H : Fin n → ↥(Dir proj M b q Ad A)) (x : X) (p : Perturbation) :
      Z n H (proj x) p ↔ π₀ (F x) + ∑ j : Fin n, p j.val • π₀ ((H j).val x) = 0 := by
    constructor
    · rintro ⟨y,he,hy⟩
      obtain ⟨L,hL,rfl⟩ := hmove y _ he
      exact (htransport n (fun j => (H j).val) (fun j => (H j).property.1)
        (fun j => (H j).property.2.1) (fun j => p j.val) L hL y).2.mpr hy
    · exact fun h => ⟨x,rfl,h⟩
  refine ⟨?_,?_,hrep⟩
  · intro n H m
    obtain ⟨x,rfl⟩ := hsurj m
    rw [hrep,← hM]
    have hp (j : ℕ) : (0 : Perturbation) j = 0 := rfl
    simp only [hp,zero_smul,Finset.sum_const_zero,add_zero]
  · intro n H
    choose U hu hb hh using fun j => (H j).property.2.2.1
    refine ⟨⋂ j, U j,isOpen_iInter_of_finite hu,mem_iInter.mpr hb,?_⟩
    intro m hm p
    obtain ⟨x,rfl⟩ := hsurj m
    have he (j : Fin n) : (H j).val x = 0 := hh j x (mem_iInter.mp hm j)
    rw [hrep,← hM]
    simp only [he,map_zero,smul_zero,Finset.sum_const_zero,add_zero]

private theorem common_smooth_open
    (proj : X → Q) (M : Set Q) (b : Q) (q : Y →L[ℝ] V)
    (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y)
    (n : ℕ) (H : Fin n → ↥(Dir proj M b q Ad A)) :
    ∃ Ω : Set X, IsOpen Ω ∧ proj ⁻¹' M ⊆ Ω ∧ ∀ j, ContDiffOn ℝ ∞ (H j).val Ω := by
  choose D ho hs hd using fun j => (H j).property.2.2.2
  refine ⟨⋂ j, D j,isOpen_iInter_of_finite ho,?_,?_⟩
  · exact fun _ h => mem_iInter.mpr (fun j => hs j h)
  · exact fun j => (hd j).mono (iInter_subset D j)

private theorem open_restriction.{v} {E : Type v} [TopologicalSpace E]
    (φ : E → Q) (S D : Set E)
    (ho : ∀ U : Set E, IsOpen U → U ⊆ S → IsOpen (φ '' U))
    (hD : IsOpen D) (hs : D ⊆ S) : IsOpenMap (fun v : D => φ v.val) := by
  intro U hU
  have he : (fun v : D => φ v.val) '' U = φ '' (Subtype.val '' U) := by
    exact (Set.image_image φ Subtype.val U).symm
  rw [he]
  apply ho _ (hD.isOpenMap_subtype_val _ hU)
  rintro _ ⟨x,_,rfl⟩
  exact hs x.property

end

section
variable {X Y V Q : Type u}
 [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X]
 [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
 [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
 [TopologicalSpace Q] [T2Space Q]

/-- The active and protected ordinary points use the same argument. On a
    protected centre choose k=0 and use pure surjectivity. The global family
    can have any size. Only its restriction to the physical slice is used. -/
private theorem one_ordinary_slice
    (proj : X → Q) (M : Set Q) (b : Q) (q : Y →L[ℝ] V)
    (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y)
    (π₀ : Y →L[ℝ] q.ker) (F : X → Y)
    (hproj : Continuous proj)
    (hz : ∀ n H m, labels proj M b q Ad A π₀ F n H m 0 ↔ m ∈ M)
    (hrep : ∀ n H x p, labels proj M b q Ad A π₀ F n H (proj x) p ↔
      π₀ (F x) + ∑ j : Fin n, p j.val • π₀ ((H j).val x) = 0)
    (Ω : Set X) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (B : X →L[ℝ] X →L[ℝ] Y)
    (x : X) (hx : x ∈ Ω) (hne : proj x ≠ b)
    (R : X →L[ℝ] V) (k : ℕ) (p z : Fin k → X)
    (c : Fin k → ↥(Dir proj M b q Ad A)) :
    let D₀ := (π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL;
    D₀.IsFredholm → D₀.index = 1 →
    (∀ y : q.ker, ∃ (v : R.ker) (a : Fin k → ℝ),
      y = D₀ v + ∑ j, a j • π₀ (B (p j) (z j))) →
    let i := fun v : R.ker => x + v.val;
    let φ := fun v : R.ker => proj (i v);
    ∀ S : Set R.ker, IsOpen S → (0:R.ker) ∈ S →
      InjOn φ S → (∀ U, IsOpen U → U ⊆ S → IsOpen (φ '' U)) →
      (∀ j v, v ∈ S → (c j).val (i v) = B (p j) (z j)) →
      ∃ W : Set Q, IsOpen W ∧ proj x ∈ W ∧
        ∀ m ∈ M ∩ W, Covers (labels proj M b q Ad A π₀ F) b m k c := by
  intro D₀ hFred hidx hspan i φ S hS hs hi ho hc
  let _ : CompleteSpace R.ker := R.isClosed_ker.isComplete.completeSpace_coe
  let _ : CompleteSpace q.ker := q.isClosed_ker.isComplete.completeSpace_coe
  let f := fun v : R.ker => π₀ (F (i v))
  let B₀ := fun j => π₀ (B (p j) (z j))
  obtain ⟨U,hU,huz,_,hsmooth,hstable,_⟩ :=
    all_additional_smooth_columns_keep_the_same_ordinary_index_and_mixed_surjectivity
      X Y V R q π₀ x F Ω hΩ hx hF B k p z hFred hidx hspan
  let W := (φ '' (S ∩ U)) ∩ ({b}ᶜ : Set Q)
  have hφx : φ 0 = proj x := by simp [φ,i]
  have hφ : Continuous φ := hproj.comp (continuous_const.add continuous_subtype_val)
  have hW : IsOpen W :=
    (ho _ (hS.inter hU) inter_subset_left).inter isClosed_singleton.isOpen_compl
  refine ⟨W,hW,⟨⟨0,⟨hs,huz⟩,hφx⟩,hne⟩,?_⟩
  rintro m ⟨hm,⟨v,⟨hvs,hvu⟩,hvm⟩,hmb⟩ n H σ hσ hσc
  obtain ⟨Ω',hop,hσΩ,hsm⟩ := common_smooth_open proj M b q Ad A n H
  let D := (S ∩ U) ∩ i ⁻¹' Ω'
  have hi' : ContDiff ℝ ∞ i := contDiff_const.add R.ker.subtypeL.contDiff
  have hD : IsOpen D := (hS.inter hU).inter (hop.preimage hi'.continuous)
  have hv : v ∈ D := ⟨⟨hvs,hvu⟩,hσΩ (show φ v ∈ M by rw [hvm]; exact hm)⟩
  have hDS : D ⊆ S := fun _ h => h.1.1
  have hDU : D ⊆ U := fun _ h => h.1.2
  let Q' := fun j v => π₀ ((H j).val (i v))
  have hQ' (j : Fin n) : ContDiffOn ℝ ∞ (Q' j) D :=
    π₀.contDiff.comp_contDiffOn ((hsm j).comp hi'.contDiffOn (fun _ h => h.2))
  have hmatch (j : Fin k) : Q' (σ j) v = B₀ j := by
    dsimp only [Q',B₀]
    rw [hσc,hc j v hvs]
  obtain ⟨O,G,hO,hOD,hdiff,hmatch',hgood,hg,hden,hreg⟩ :=
    the_protected_arc_and_one_regular_set_keep_all_retained_points
      (↥R.ker) (↥q.ker) f D hD (hsmooth.mono hDU) k B₀
      (fun w hw => hstable w (hDU hw)) n Fin.val Fin.val_injective σ hσ Q' hQ'
  let eq := fun t : R.ker × Perturbation =>
    f t.1 + ∑ j : Fin n, t.2 j.val • Q' j t.1
  have h₀ : eq (v,0) = 0 :=
    (hrep n H (i v) 0).mp ((hz n H _).mpr (show φ v ∈ M by rw [hvm]; exact hm))
  rw [← hvm]
  exact ordinary_patch (labels proj M b q Ad A π₀ F n H) b D φ hφ (hi.mono hDS)
    (open_restriction φ S D ho hD hDS) eq (fun t _ => hrep n H (i t))
    v (fun h => hmb (hvm.symm.trans h)) h₀ O G hO (hmatch' v hv hmatch) hOD hdiff
    (fun t h => ⟨(hgood t h).1,(hgood t h).2.1⟩) hg hden hreg

end

theorem actual_ordinary_columns :
    ∀ {P X Y V Q : Type u}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [TopologicalSpace Q] [T2Space Q]
      (proj : X → Q)
      (M : Set Q)
      (b : Q)
      (q : Y →L[ℝ] V)
      (Ad : (X → X) → Prop)
      (A : (X → X) → Y →ₗ[ℝ] Y),
    Continuous proj →
    IsOpenMap proj →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    (∀ y z, proj y = proj z → ∃ F, Ad F ∧ F y = z) →
    Ad id →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∃ L : X →ₗ[ℝ] X, ∀ y z, F (y+z) = F y + L z) →
    (∀ F, Ad F → ContDiff ℝ ∞ F) →
    A id = LinearMap.id →
    (∀ F H, Ad F → Ad H → A (F ∘ H) = (A F).comp (A H)) →
    ∀ (B : X →L[ℝ] X →L[ℝ] Y),
    (∀ F, Ad F → ∀ L : X →ₗ[ℝ] X, (∀ y z, F (y+z) = F y + L z) →
       ∀ p z, A F (B p z) = B (L p) (L z)) →
    (∀ p z, q (B p z) = 0) →
    IsCompact M →
    b ∈ M →
    ∀ (G : P → X → X)
      (x : X),
    proj x ≠ b →
    ∀ (U : P →L[ℝ] X)
      (R : X →L[ℝ] V)
      (e : P ≃L[ℝ] V),
    (∀ p, e p = R (U p)) →
    ∀ (J : P → X → X),
    (∀ z, G 0 z = z) →
    ContDiff ℝ ∞ (fun t : P × X => G t.1 t.2) →
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) →
    (∀ p, Ad (G p)) →
    (∀ p, Ad (J p)) →
    (∀ z, ContDiff ℝ ∞ (fun p => J p z)) →
    (∀ p z, J p (G p z) = z) →
    ∀ (c : X → P)
      (D₀ : Set X),
    c x = 0 →
    ContinuousAt c x →
    IsOpen D₀ →
    x ∈ D₀ →
    (∀ s ∈ D₀, ∀ t ∈ D₀, s - x ∈ R.ker → t - x ∈ R.ker →
        ∀ F, Ad F → F s = t → F = id) →
    (∀ᶠ z in 𝓝 x, G (c z) z ∈ D₀ ∧ G (c z) z - x ∈ R.ker) →
    let i := fun v : R.ker => x + v.val;
    let φ := fun v : R.ker => proj (i v);
    let Directions : Set (X → Y) := {c | (∀ x, q (c x) = 0) ∧ (∀ F, Ad F → ∀ x, c (F x) = A F (c x)) ∧
      (∃ U : Set Q, IsOpen U ∧ b ∈ U ∧ ∀ x, proj x ∈ U → c x = 0) ∧
      ∃ Ω : Set X, IsOpen Ω ∧ proj ⁻¹' M ⊆ Ω ∧ ContDiffOn ℝ ∞ c Ω};
    ∃ S : Set R.ker, IsOpen S ∧ (0:R.ker) ∈ S ∧ InjOn φ S ∧
      (∀ L, IsOpen L → L ⊆ S → IsOpen (φ '' L)) ∧
      ∀ p z : X, ∃ H : ↥Directions, ∀ v ∈ S, H.val (i v) = B p z := by
  intro P X Y V Q _ _ _ _ _ _ _ _ _ _ _ _ _
    proj M b q Ad A hπ hop hfix hact hid hcomp hinv haff hsm hI hA
      B hB hq hM hb G x hx U R e he
      J hzero hg horbit hGa hJa hJ hrev
      c D₀ hc hcont hD₀ hxd hstrong hnear i φ Directions
  have hmove (y z : X) (hyz : proj y = proj z) :
      ∃ F H : X → X, Ad H ∧ F y = z ∧ H ∘ F = id ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H := by
    obtain ⟨F,hF,hz⟩ := hact _ _ hyz
    obtain ⟨H,hH,hHF,_⟩ := hinv _ hF
    exact ⟨F,H,hH,hz,hHF,hsm _ hF,hsm _ hH⟩
  let D := {y : X | y ∈ D₀ ∧ y-x ∈ R.ker ∧ proj y ≠ b}
  let r := fun z => G (c z) z
  have hr (z : X) : proj (r z) = proj z := hfix _ (hGa _) z
  have hret : ∀ᶠ z in 𝓝 x, r z ∈ D ∧ Ad (J (c z)) ∧ J (c z) (r z) = z := by
    have hn : ∀ᶠ z in 𝓝 x, proj z ≠ b := hπ.continuousAt.eventually_ne hx
    filter_upwards [hnear,hn] with z hz hn'
    exact ⟨⟨hz.1,hz.2,fun h => hn' ((hr z).symm.trans h)⟩,hJa _,hrev _ _⟩
  obtain ⟨O,W,a,hO,hxO,hcO,hOD,_hW,_,ha,_,hMW,hΩ,hext⟩ :=
    saturated_smooth_column_for_the_same_return G x U R e hzero hg horbit he c hc hcont
      (hnear.mono (fun _ h => h.2)) proj hπ hop Ad A hfix hcomp haff hmove B hB D J
      hJ hret hid hinv hI hA M hM
  have hnob (z : X) (h : z ∈ O) : proj z ≠ b :=
    fun he' => (hOD z h).2.2.2 ((hr z).trans he')
  have hbw : b ∈ (closure W)ᶜ := by
    rcases hMW hb with h|⟨z,hz,he'⟩
    · exact h
    · exact False.elim (hnob z hz he')
  let χ : ContDiffBump x := ⟨a/2,a,by linarith,by linarith⟩
  let S := i ⁻¹' (O ∩ D₀ ∩ Metric.ball x (a/2))
  have hS : IsOpen S :=
    ((hO.inter hD₀).inter Metric.isOpen_ball).preimage (continuous_const.add continuous_subtype_val)
  have h₀ : (0:R.ker) ∈ S := by
    have h : i 0 = x := by simp [i]
    change i 0 ∈ O ∩ D₀ ∩ Metric.ball x (a/2)
    rw [h]
    exact ⟨⟨hxO,hxd⟩,Metric.mem_ball_self (by linarith)⟩
  have hslice (v : R.ker) : i v - x = v.val := by simp [i]
  have hD (v : R.ker) (hv : v ∈ S) : i v ∈ D :=
    ⟨hv.1.2,by rw [hslice]; exact v.property,hnob _ hv.1.1⟩
  have hiss (F : X → X) (hF : Ad F) (z : X) (hz : z ∈ D) (hFz : F z ∈ D) :
      F = id := hstrong z hz.1 _ hFz.1 hz.2.1 hFz.2.1 _ hF rfl
  have hown (v : R.ker) (hv : v ∈ S) : r (i v) = i v :=
    congrFun (hiss _ (hGa (c (i v))) _ (hD v hv) (hOD _ hv.1.1).2) (i v)
  have hrcont : ContinuousOn (fun z => r z - x) O :=
    (hg.continuous.comp_continuousOn (hcO.continuousOn.prodMk continuousOn_id)).sub
      continuousOn_const
  refine ⟨S,hS,h₀,?_,?_,?_⟩
  · intro v hv w hw he'
    obtain ⟨F,hF,hFv⟩ := hact (i v) (i w) he'
    have hd : F (i v) ∈ D := by rw [hFv]; exact hD w hw
    have hFid := hiss F hF _ (hD v hv) hd
    rw [hFid,id_eq] at hFv
    change x + v.val = x + w.val at hFv
    exact Subtype.ext (add_left_cancel hFv)
  · intro L hL hLS
    obtain ⟨A₀,hA₀,hLA⟩ := (isOpen_induced_iff (f := (Subtype.val : R.ker → X))).mp hL
    have he' : φ '' L = proj '' (O ∩ (fun z => r z - x) ⁻¹' A₀) := by
      ext m
      constructor
      · rintro ⟨v,hv,rfl⟩
        refine ⟨i v,⟨(hLS hv).1.1,?_⟩,rfl⟩
        change r (i v) - x ∈ A₀
        rw [hown _ (hLS hv),hslice]
        exact (show v ∈ (Subtype.val : R.ker → X) ⁻¹' A₀ by rw [hLA]; exact hv)
      · rintro ⟨z,⟨hz,hh⟩,rfl⟩
        let v : R.ker := ⟨r z-x,(hOD z hz).1⟩
        have hiv : i v = r z := by change x + (r z - x) = r z; abel
        refine ⟨v,?_,?_⟩
        · rw [← hLA]
          exact hh
        · exact (congrArg proj hiv).trans (hr z)
    rw [he']
    exact hop _ (hrcont.isOpen_inter_preimage hO hA₀)
  · intro p z
    have hout (y : X) (_ : y ∈ D) (h : y ∉ Metric.closedBall x a) :
        χ y • B p z = 0 := by
      have hn : ¬ dist y x ≤ a := fun hy => h (Metric.mem_closedBall.mpr hy)
      rw [χ.zero_of_le_dist (lt_of_not_ge hn).le,zero_smul]
    have hdesc (F : X → X) (hF : Ad F) (y : X) (hy : y ∈ D) (hFy : F y ∈ D) :
        A F (χ y • B p z) = χ (F y) • B p z := by
      simp only [hiss F hF y hy hFy,hI,LinearMap.id_apply,id_eq]
    obtain ⟨H,hH,hmiss,hAd,hg',hoff,hsm'⟩ := hext p z χ χ.contDiff hout hdesc
    have hqH : ∀ x, q (H x) = 0 := by
      refine saturated_has_zero_scalar q Ad A D (fun y => χ y • B p z) H ?_ hH hmiss
      intro F hF y _
      obtain ⟨L,hL⟩ := haff F hF
      rw [map_smul,hB F hF L hL,map_smul,hq,smul_zero]
    have hdir : H ∈ Dir proj M b q Ad A := by
      refine ⟨hqH,hAd,⟨(closure W)ᶜ,isClosed_closure.isOpen_compl,hbw,?_⟩,
        ⟨_,hΩ,fun _ h => hMW h,hsm'⟩⟩
      exact fun y hy => hoff y (fun h => hy (subset_closure h))
    refine ⟨⟨H,hdir⟩,?_⟩
    intro v hv
    change H (i v) = B p z
    rw [hg' _ (hD v hv),χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hv.2),one_smul]

private theorem checkedExpected :
  ∀ {P X Y V Q : Type u}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [TopologicalSpace Q] [T2Space Q]
      (proj : X → Q)
      (M : Set Q)
      (b : Q)
      (q : Y →L[ℝ] V)
      (Ad : (X → X) → Prop)
      (A : (X → X) → Y →ₗ[ℝ] Y),
    Continuous proj →
    IsOpenMap proj →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    (∀ y z, proj y = proj z → ∃ F, Ad F ∧ F y = z) →
    Ad id →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∃ L : X →ₗ[ℝ] X, ∀ y z, F (y+z) = F y + L z) →
    (∀ F, Ad F → ContDiff ℝ ∞ F) →
    A id = LinearMap.id →
    (∀ F H, Ad F → Ad H → A (F ∘ H) = (A F).comp (A H)) →
    ∀ (B : X →L[ℝ] X →L[ℝ] Y),
    (∀ F, Ad F → ∀ L : X →ₗ[ℝ] X, (∀ y z, F (y+z) = F y + L z) →
       ∀ p z, A F (B p z) = B (L p) (L z)) →
    (∀ p z, q (B p z) = 0) →
    IsCompact M →
    b ∈ M →
    ∀ (G : P → X → X)
      (x : X),
    proj x ≠ b →
    ∀ (U : P →L[ℝ] X)
      (R : X →L[ℝ] V)
      (e : P ≃L[ℝ] V),
    (∀ p, e p = R (U p)) →
    ∀ (J : P → X → X),
    (∀ z, G 0 z = z) →
    ContDiff ℝ ∞ (fun t : P × X => G t.1 t.2) →
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) →
    (∀ p, Ad (G p)) →
    (∀ p, Ad (J p)) →
    (∀ z, ContDiff ℝ ∞ (fun p => J p z)) →
    (∀ p z, J p (G p z) = z) →
    ∀ (c : X → P)
      (D₀ : Set X),
    c x = 0 →
    ContinuousAt c x →
    IsOpen D₀ →
    x ∈ D₀ →
    (∀ s ∈ D₀, ∀ t ∈ D₀, s - x ∈ R.ker → t - x ∈ R.ker →
        ∀ F, Ad F → F s = t → F = id) →
    (∀ᶠ z in 𝓝 x, G (c z) z ∈ D₀ ∧ G (c z) z - x ∈ R.ker) →
    let i := fun v : R.ker => x + v.val;
    let φ := fun v : R.ker => proj (i v);
    let Directions : Set (X → Y) := {c | (∀ x, q (c x) = 0) ∧ (∀ F, Ad F → ∀ x, c (F x) = A F (c x)) ∧
      (∃ U : Set Q, IsOpen U ∧ b ∈ U ∧ ∀ x, proj x ∈ U → c x = 0) ∧
      ∃ Ω : Set X, IsOpen Ω ∧ proj ⁻¹' M ⊆ Ω ∧ ContDiffOn ℝ ∞ c Ω};
    ∃ S : Set R.ker, IsOpen S ∧ (0:R.ker) ∈ S ∧ InjOn φ S ∧
      (∀ L, IsOpen L → L ⊆ S → IsOpen (φ '' L)) ∧
      ∀ p z : X, ∃ H : ↥Directions, ∀ v ∈ S, H.val (i v) = B p z := actual_ordinary_columns.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFiniteOrbitColumnsGiveTheActualOrdinarySlices
