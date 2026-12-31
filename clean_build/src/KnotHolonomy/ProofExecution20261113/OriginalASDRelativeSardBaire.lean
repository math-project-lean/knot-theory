import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeNonlinearObstructionReduction
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
open Set Function Filter ContinuousLinearMap MeasureTheory
open scoped BigOperators Topology MeasureTheory ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeSardBaire

universe u v w z s

def original_relative_right_inverse_splits_the_same_allowed_parameter_spaceExpected : Prop :=
    ∀ (Par : Type u) [NormedAddCommGroup Par] [NormedSpace ℝ Par] (c : ℕ),
    let C := EuclideanSpace ℝ (Fin c);
    ∀ (L : Par →L[ℝ] C) (J : C →L[ℝ] Par),
      L.comp J = ContinuousLinearMap.id ℝ C →
      ∃ e : Par ≃L[ℝ] (L.ker × C),
        (∀ p : Par, ((e p).1 : Par) = p - J (L p) ∧ (e p).2 = L p) ∧
        (∀ q : L.ker × C, e.symm q = (q.1 : Par) + J q.2)

def finite_smooth_critical_values_are_null_in_the_original_direction_coordinatesExpected : Prop :=
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (n : ℕ),
    let C := EuclideanSpace ℝ (Fin n);
    ∀ (U : Set E) (f : E → C), IsOpen U → ContDiffOn ℝ ∞ f U →
      (volume : Measure C) (f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}) = 0

def original_relative_asd_finite_parameter_graph_has_dense_open_regularity_on_each_inner_boxExpected : Prop :=
    ∀ (Par : Type u) (K : Type v)
      [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
      [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [FiniteDimensional ℝ K]
      (c : ℕ),
    let C := EuclideanSpace ℝ (Fin c);
    let A := (Par × K) × C;
    let jC := ContinuousLinearMap.inr ℝ (Par × K) C;
    let jA := ContinuousLinearMap.inl ℝ (Par × K) C;
    let jK := ContinuousLinearMap.inr ℝ Par K;
    ∀ (g : A → C) (O : Set A) (D : A →L[ℝ] C),
      IsOpen O → ((0,0),0) ∈ O → ContDiffOn ℝ ∞ g O → g ((0,0),0) = 0 →
      HasFDerivAt g D ((0,0),0) → D.comp jC = ContinuousLinearMap.id ℝ C →
    ∃ (U : Set (Par × K)) (V : Set C) (h : Par × K → C),
      IsOpen U ∧ IsOpen V ∧ (0,0) ∈ U ∧ 0 ∈ V ∧ h (0,0) = 0 ∧
      MapsTo h U V ∧ ContDiffOn ℝ ∞ h U ∧
      (∀ p ∈ U, ∀ q ∈ V, (p,q) ∈ O ∧ (g (p,q) = 0 ↔ q = h p)) ∧
      ∀ (P : Set Par) (W : Set K) (Q : Set C) (L : Set K),
        IsOpen P → IsOpen W → IsOpen Q → P ×ˢ W ⊆ U → Q ⊆ V →
        IsCompact L → L ⊆ W →
        let O₀ := P ×ˢ Q;
        let good := {a ∈ O₀ | ∀ k ∈ L, g ((a.1,k),a.2) = 0 →
          Function.Surjective ((fderiv ℝ g ((a.1,k),a.2)).comp (jA.comp jK))};
        IsOpen good ∧ O₀ ⊆ closure good

def original_countable_relative_cutoffs_select_a_regular_small_perturbation_sequenceExpected : Prop :=
    ∀ (Par : Type u) (X : Type v) (Y : Type w)
      [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (F : Par × X → Y) (allowedZeros : Set (Par × X)) (O : Set Par),
      IsOpen O → (0 : Par) ∈ O →
    let regular := fun (p : Par) (x : X) =>
      Function.Surjective (fderiv ℝ (fun x' : X => F (p,x')) x);
    ∀ (V I B : ℕ → Set Par),
      (∀ i, IsOpen (V i) ∧ IsClosed (I i) ∧ I i ⊆ V i ∧
        B i ⊆ V i ∧ closure (B i) ∩ V i ⊆ B i ∧ V i ⊆ closure (V i \ B i)) →
      (∀ p ∈ O, ∀ x : X, (p,x) ∈ allowedZeros → F (p,x) = 0 → ¬ regular p x →
        ∃ i, p ∈ I i ∩ B i) →
      ∃ G : Set Par,
        G = O \ (⋃ i : ℕ, I i ∩ B i) ∧ IsGδ G ∧ O ⊆ closure G ∧
        (∀ p ∈ G, ∀ x : X, (p,x) ∈ allowedZeros → F (p,x) = 0 → regular p x) ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ p : ℕ → Par,
            Tendsto p atTop (𝓝 0) ∧ ∀ j : ℕ, p j ∈ G ∧ ‖p j‖ < min (ε / 2) (1 / (j + 1 : ℝ))

run_cmd Lean.logInfo "AGY25 SPLITTING_BEGIN"

theorem original_relative_right_inverse_splits_the_same_allowed_parameter_space :
    original_relative_right_inverse_splits_the_same_allowed_parameter_spaceExpected.{u} := by
  intro Par _ _ c C L J hLJ
  have hright : Function.RightInverse J L := fun q => DFunLike.congr_fun hLJ q
  let e := (ContinuousLinearEquiv.equivOfRightInverse L J hright).trans
    (ContinuousLinearEquiv.prodComm ℝ C L.ker)
  refine ⟨e, fun p => ⟨rfl, rfl⟩, fun q => ?_⟩
  change J q.2 + (q.1 : Par) = (q.1 : Par) + J q.2
  exact add_comm _ _

run_cmd Lean.logInfo "AGY25 SPLITTING_END"

/- Closed inner cutoffs turn relatively closed bad loci into closed nowhere dense sets
in the original parameter space. No compactness of that Banach space is used. -/
private theorem closed_cutoff_bad_locus {P : Type*} [TopologicalSpace P]
    (V I B : Set P) (hI : IsClosed I) (hIV : I ⊆ V)
    (hB : closure B ∩ V ⊆ B) (hd : V ⊆ closure (V \ B)) :
    IsClosed (I ∩ B) ∧ Dense (I ∩ B)ᶜ := by
  have hclosed : IsClosed (I ∩ B) := by
    have heq : I ∩ B = I ∩ closure B := by
      apply Subset.antisymm
      · intro x hx; exact ⟨hx.1, subset_closure hx.2⟩
      · intro x hx
        exact ⟨hx.1, hB ⟨hx.2, hIV hx.1⟩⟩
    rw [heq]
    exact hI.inter isClosed_closure
  refine ⟨hclosed, dense_iff_inter_open.mpr ?_⟩
  intro T hT hne
  by_contra hn
  have hsub : T ⊆ I ∩ B := by
    intro x hx
    by_contra hbad
    exact hn ⟨x, hx, hbad⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hyT,hy⟩ := mem_closure_iff.mp (hd (hIV (hsub hx).1)) T hT hx
  exact hy.2 (hsub hyT).2

run_cmd Lean.logInfo "AGY25 BAIRE_BEGIN"

theorem original_countable_relative_cutoffs_select_a_regular_small_perturbation_sequence :
    original_countable_relative_cutoffs_select_a_regular_small_perturbation_sequenceExpected.{u,v,w} := by
  classical
  intro Par X Y _ _ _ _ _ _ _ F allowedZeros O hO h0 regular V I B hlocal hcover
  let S : ℕ → Set Par := fun i => I i ∩ B i
  have hS (i : ℕ) : IsClosed (S i) ∧ Dense (S i)ᶜ :=
    closed_cutoff_bad_locus (V i) (I i) (B i) (hlocal i).2.1
      (hlocal i).2.2.1 (hlocal i).2.2.2.2.1 (hlocal i).2.2.2.2.2
  let H : Set Par := ⋂ i : ℕ, (S i)ᶜ
  have hdH : Dense H := dense_iInter_of_isOpen
    (fun i => (hS i).1.isOpen_compl) (fun i => (hS i).2)
  let G : Set Par := O \ (⋃ i : ℕ, I i ∩ B i)
  have hG : G = O ∩ H := by ext p; simp [G,H,S]
  have hgδ : IsGδ G := by
    rw [hG]
    exact hO.isGδ.inter (IsGδ.iInter (fun i => (hS i).1.isOpen_compl.isGδ))
  have hdG : O ⊆ closure G := by
    intro p hp
    rw [hG]
    exact hO.inter_closure ⟨hp, hdH p⟩
  refine ⟨G, rfl, hgδ, hdG, ?_, ?_⟩
  · intro p hp x hx hz
    by_contra hbad
    obtain ⟨i,hi⟩ := hcover p hp.1 x hx hz hbad
    exact hp.2 (mem_iUnion.mpr ⟨i,hi⟩)
  · intro ε hε
    have hex (j : ℕ) : ∃ p ∈ G, ‖p‖ < min (ε / 2) (1 / (j + 1 : ℝ)) := by
      have hr : 0 < min (ε / 2) (1 / (j + 1 : ℝ)) :=
        lt_min (half_pos hε) (by positivity)
      obtain ⟨p,hp,hn⟩ := Metric.mem_closure_iff.mp (hdG h0) _ hr
      exact ⟨p,hp,by simpa only [dist_zero_left] using hn⟩
    choose p hpg hpn using hex
    refine ⟨p, ?_, fun j => ⟨hpg j,hpn j⟩⟩
    apply squeeze_zero_norm (fun j => (hpn j).le.trans (min_le_right _ _))
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

run_cmd Lean.logInfo "AGY25 BAIRE_END"

/- Finite dimensional targets supply an actual continuous right inverse. Its
composition with nearby operators remains invertible. -/
private theorem isOpen_surjective_to_finite {E C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] :
    IsOpen {T : E →L[ℝ] C | Function.Surjective T} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro T hT
  obtain ⟨j,hj⟩ := T.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hT)
  let J : C →L[ℝ] E := ⟨j,j.continuous_of_finiteDimensional⟩
  have hTJ : T.comp J = ContinuousLinearMap.id ℝ C := by
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun hj x
  have hc : ContinuousAt (fun S : E →L[ℝ] C => S.comp J) T := by fun_prop
  have hi : (T.comp J).IsInvertible := by
    rw [hTJ]
    exact ⟨ContinuousLinearEquiv.refl ℝ C,rfl⟩
  filter_upwards [hc.tendsto.eventually hi.eventually_nhds] with S hS
  obtain ⟨e,he⟩ := hS
  intro y
  refine ⟨J (e.symm y), ?_⟩
  exact (DFunLike.congr_fun he (e.symm y)).symm.trans (e.apply_symm_apply y)

private theorem isOpen_compact_regular_parameters {A K C : Type*}
    [TopologicalSpace A] [TopologicalSpace K]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set A) (L : Set K) (f : A × K → C) (R : A × K → E →L[ℝ] C)
    (hT : IsOpen T) (hL : IsCompact L)
    (hf : ∀ a ∈ T, ∀ k ∈ L, ContinuousAt f (a,k))
    (hR : ∀ a ∈ T, ∀ k ∈ L, ContinuousAt R (a,k)) :
    IsOpen {a ∈ T | ∀ k ∈ L, f (a,k) = 0 → Function.Surjective (R (a,k))} := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have he (k : K) (hk : k ∈ L) : ∀ᶠ z : A × K in 𝓝 (a,k),
      f z = 0 → Function.Surjective (R z) := by
    by_cases hz : f (a,k) = 0
    · have hs := ha.2 k hk hz
      filter_upwards [(hR a ha.1 k hk).tendsto.eventually
        (isOpen_surjective_to_finite.mem_nhds hs)] with z hsz
      exact fun _ => hsz
    · filter_upwards [(hf a ha.1 k hk).eventually_ne hz] with z hz'
      exact fun hzero => (hz' hzero).elim
  have hall := hL.eventually_forall_of_forall_eventually
    (P := fun b k => f (b,k) = 0 → Function.Surjective (R (b,k))) he
  filter_upwards [hT.mem_nhds ha.1,hall] with b hb hball
  exact ⟨hb,hball⟩

run_cmd Lean.logInfo "AGY25 COMPACT_OPENNESS_END"

/- The auxiliary consumer keeps its Sard premise explicit. The unconditional
contract declaration below instantiates it with the proved finite Sard theorem. -/
theorem original_relative_inner_box_regularity_of_finite_sard
    (hsard : finite_smooth_critical_values_are_null_in_the_original_direction_coordinatesExpected.{v}) :
    original_relative_asd_finite_parameter_graph_has_dense_open_regularity_on_each_inner_boxExpected.{u,v} := by
  classical
  intro Par K _ _ _ _ _ _ _ c C A jC jA jK g O D hO h0 hg hg0 hD hi
  obtain ⟨U,V,h,hU,hV,h0U,h0V,hh0,hmap,hsm,hgraph,hder⟩ :=
    OriginalASDRelativeNonlinearObstructionReduction.original_relative_finite_parameter_graph_preserves_regular_value_detection
      Par K c g O D hO h0 hg hg0 hD hi
  refine ⟨U,V,h,hU,hV,h0U,h0V,hh0,hmap,hsm,hgraph,?_⟩
  intro P W Q L hP hW hQ hPW hQV hL hLW O₀ good
  let ev : (Par × C) × K → A := fun z => ((z.1.1,z.2),z.1.2)
  have hcev : Continuous ev := by fun_prop
  have hpt (a : Par × C) (ha : a ∈ O₀) (k : K) (hk : k ∈ L) : ev (a,k) ∈ O :=
    (hgraph (a.1,k) (hPW ⟨ha.1,hLW hk⟩) a.2 (hQV ha.2)).1
  have hcg (a : Par × C) (ha : a ∈ O₀) (k : K) (hk : k ∈ L) :
      ContDiffAt ℝ ∞ g (ev (a,k)) := hg.contDiffAt (hO.mem_nhds (hpt a ha k hk))
  have hopen : IsOpen good := by
    apply isOpen_compact_regular_parameters O₀ L (fun z => g (ev z))
      (fun z => (fderiv ℝ g (ev z)).comp (jA.comp jK)) (hP.prod hQ) hL
    · intro a ha k hk
      exact (hcg a ha k hk).continuousAt.comp hcev.continuousAt
    · intro a ha k hk
      have hcf := (hcg a ha k hk).continuousAt_fderiv (by simp)
      have hcomp := hcf.comp hcev.continuousAt
      fun_prop
  refine ⟨hopen, ?_⟩
  intro a ha
  rw [mem_closure_iff]
  intro T hT haT
  let f : K → C := fun k => h (a.1,k)
  have hf : ContDiffOn ℝ ∞ f W :=
    hsm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun k hk => hPW ⟨ha.1,hk⟩)
  let bad := f '' {k ∈ W | ¬ Function.Surjective (fderiv ℝ f k)}
  have hnull : (volume : Measure C) bad = 0 := hsard K c W f hW hf
  have hdense : Dense badᶜ := (volume : Measure C).dense_of_ae (by
    rw [ae_iff]
    simpa using hnull)
  let TQ : Set C := Q ∩ (fun q : C => (a.1,q)) ⁻¹' T
  have hTQ : IsOpen TQ := hQ.inter (hT.preimage (by fun_prop))
  have hneTQ : TQ.Nonempty := ⟨a.2,ha.2,haT⟩
  obtain ⟨q,hqT,hqgood⟩ := hdense.inter_open_nonempty TQ hTQ hneTQ
  refine ⟨(a.1,q),hqT.2,⟨⟨ha.1,hqT.1⟩,?_⟩⟩
  intro k hk hzero
  have hku : (a.1,k) ∈ U := hPW ⟨ha.1,hLW hk⟩
  have hqeq : q = h (a.1,k) :=
    (hgraph (a.1,k) hku q (hQV hqT.1)).2.mp hzero
  have hreg : Function.Surjective (fderiv ℝ f k) := by
    by_contra hn
    exact hqgood ⟨k,⟨hLW hk,hn⟩,hqeq.symm⟩
  obtain ⟨e,he,hd,hequiv⟩ := hder (a.1,k) hku
  have hdf : fderiv ℝ f k = (fderiv ℝ h (a.1,k)).comp jK := by
    have hh := (hsm.contDiffAt (hU.mem_nhds hku)).differentiableAt (by simp)
    exact (hh.hasFDerivAt.comp k
      ((hasFDerivAt_const a.1 k).prodMk (hasFDerivAt_id (𝕜 := ℝ) k))).fderiv
  rw [hdf] at hreg
  have hreg' := hequiv.mp hreg
  simpa only [← hqeq] using hreg'

run_cmd Lean.logInfo "AGY25 LOCAL_SARD_CONSUMER_END"

/- A surjective linear pullback reduces the case dim E ≤ dim C to the
same-dimensional Jacobian theorem, including all zero-dimensional cases. -/
private theorem critical_values_null_of_linear_pullback {E C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [MeasurableSpace C] [BorelSpace C]
    (μ : Measure C) [μ.IsAddHaarMeasure]
    (P : C →L[ℝ] E) (hP : Function.Surjective P)
    (U : Set E) (f : E → C) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    μ (f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  classical
  let s := {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}
  let t := P ⁻¹' s
  let F : C → C := fun x => f (P x)
  let D : C → C →L[ℝ] C := fun x => (fderiv ℝ f (P x)).comp P
  have hFD (x : C) (hx : x ∈ t) : HasFDerivWithinAt F (D x) t x := by
    have hdiff := (hf.contDiffAt (hU.mem_nhds hx.1)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp x P.hasFDerivAt).hasFDerivWithinAt
  have hdet (x : C) (hx : x ∈ t) : (D x).det = 0 := by
    by_contra hne
    let e := (D x).toLinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hne)
    have hsurj : Function.Surjective (D x) := by
      intro y
      refine ⟨e.symm y, ?_⟩
      exact (LinearMap.equivOfIsUnitDet_apply _ _).symm.trans (e.apply_symm_apply y)
    change Function.Surjective ((fderiv ℝ f (P x)) ∘ P) at hsurj
    exact hx.2 hsurj.of_comp
  have heq : F '' t = f '' s := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩; exact ⟨P x,hx,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,rfl⟩ := hP x
      exact ⟨y,hx,rfl⟩
  rw [← heq]
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hFD hdet

theorem finite_smooth_critical_values_null_of_domain_finrank_le
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hdim : Module.finrank ℝ E ≤ n)
    (U : Set E) (f : E → EuclideanSpace ℝ (Fin n))
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  classical
  let C := EuclideanSpace ℝ (Fin n)
  have hdim' : Module.finrank ℝ E ≤ Module.finrank ℝ C := by simpa [C] using hdim
  have hr : Cardinal.lift.{0} (Module.rank ℝ E) ≤ Cardinal.lift.{u} (Module.rank ℝ C) := by
    simpa only [← Module.finrank_eq_rank,Cardinal.lift_natCast] using
      (show (Module.finrank ℝ E : Cardinal.{u}) ≤ Module.finrank ℝ C from by exact_mod_cast hdim')
  obtain ⟨j,hj⟩ := lift_rank_le_iff_exists_linearMap.mp hr
  obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let P : C →L[ℝ] E := ⟨p,p.continuous_of_finiteDimensional⟩
  have hP : Function.Surjective P := fun x => ⟨j x, DFunLike.congr_fun hp x⟩
  exact critical_values_null_of_linear_pullback volume P hP U f hU hf

theorem finite_smooth_critical_values_null_in_zero_target_dimension
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (f : E → EuclideanSpace ℝ (Fin 0)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 0)))
      (f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  have he : {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.2 (fun y => ⟨0,Subsingleton.elim _ _⟩)
  simp only [he,image_empty,measure_empty]

run_cmd Lean.logInfo "AGY25 SARD_DOMAIN_LE_TARGET_END"

/- An outer-measure covering estimate. Images need not be measurable. -/
open scoped NNReal ENNReal

private theorem image_null_of_arbitrarily_small_local_volume_ratio
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure Z) (f : E → Z) (s : Set E)
    (hfinite : μ s ≠ ⊤)
    (hlocal : ∀ a : ℝ≥0, 0 < a → ∀ x ∈ s, ∀ δ : ℝ, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ r < δ ∧
        ν (f '' (s ∩ Metric.closedBall x r)) ≤ a * μ (Metric.closedBall x r)) :
    ν (f '' s) = 0 := by
  classical
  have hbound (a : ℝ≥0) (ha : 0 < a) : ν (f '' s) ≤ a * (μ s + 1) := by
    let radii : E → Set ℝ := fun x => {r | 0 < r ∧
      ν (f '' (s ∩ Metric.closedBall x r)) ≤ a * μ (Metric.closedBall x r)}
    have hradii (x : E) (hx : x ∈ s) (δ : ℝ) (hδ : 0 < δ) :
        (radii x ∩ Ioo 0 δ).Nonempty := by
      obtain ⟨r,hr,hrδ,hvol⟩ := hlocal a ha x hx δ hδ
      exact ⟨r,⟨hr,hvol⟩,hr,hrδ⟩
    obtain ⟨t,r,ht,hts,hr,hcover,hvol⟩ :=
      Besicovitch.exists_closedBall_covering_tsum_measure_le μ
        (ε := 1) one_ne_zero radii s hradii
    let : Encodable t := ht.toEncodable
    have hcover' : s ⊆ ⋃ x : t, Metric.closedBall x (r x) := by
      simpa only [biUnion_eq_iUnion] using hcover
    calc
      ν (f '' s) ≤ ν (⋃ x : t, f '' (s ∩ Metric.closedBall x (r x))) := by
        apply measure_mono
        rw [← image_iUnion,← inter_iUnion]
        exact image_mono (subset_inter Subset.rfl hcover')
      _ ≤ ∑' x : t, ν (f '' (s ∩ Metric.closedBall x (r x))) := measure_iUnion_le _
      _ ≤ ∑' x : t, a * μ (Metric.closedBall x (r x)) :=
        ENNReal.tsum_le_tsum (fun x => (hr x x.2).2)
      _ ≤ a * (μ s + 1) := by rw [ENNReal.tsum_mul_left]; gcongr
  have ht : Tendsto (fun a : ℝ≥0 => (a : ℝ≥0∞) * (μ s + 1))
      (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun a : ℝ≥0 => (a : ℝ≥0∞) * (μ s + 1))
        (𝓝 0) (𝓝 ((0 : ℝ≥0∞) * (μ s + 1))) := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_coe.mpr (tendsto_id : Tendsto (fun a : ℝ≥0 => a) (𝓝 0) (𝓝 0)))
      (Or.inr (show μ s + 1 ≠ ⊤ from ENNReal.add_ne_top.mpr ⟨hfinite, ENNReal.one_ne_top⟩))
    simpa only [zero_mul] using hh.mono_left nhdsWithin_le_nhds
  exact le_antisymm (ge_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact hbound a ha)) bot_le

run_cmd Lean.logInfo "AGY25 OUTER_VOLUME_COVER_END"

open MeasureTheory.Measure Metric

private theorem small_power_ball_volume_ratio {E C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace C] [BorelSpace C]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure C) [ν.IsAddHaarMeasure]
    (k : ℕ) (hdim : Module.finrank ℝ E < k * Module.finrank ℝ C)
    (B : ℝ) (hB : 0 ≤ B) (a : ℝ≥0) (ha : 0 < a)
    (δ : ℝ) (hδ : 0 < δ) (x : E) (y : C) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧
      ν (Metric.closedBall y (B * r ^ k)) ≤ a * μ (Metric.closedBall x r) := by
  let d := k * Module.finrank ℝ C - Module.finrank ℝ E
  have hd : 0 < d := Nat.sub_pos_of_lt hdim
  let A : ℝ≥0∞ := ENNReal.ofReal (B ^ Module.finrank ℝ C) * ν (Metric.closedBall 0 1)
  let b : ℝ≥0∞ := μ (Metric.closedBall 0 1)
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have hb : 0 < b := measure_closedBall_pos μ (0:E) zero_lt_one
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ d) * A) (𝓝 0) (𝓝 0) := by
    have hh : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ d) * A)
        (𝓝 0) (𝓝 (ENNReal.ofReal ((0:ℝ) ^ d) * A)) := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).pow d))
      (Or.inr hA)
    simpa only [zero_pow hd.ne',ENNReal.ofReal_zero,zero_mul] using hh
  have hbound : ∀ᶠ r : ℝ in 𝓝 0, ENNReal.ofReal (r ^ d) * A < a * b :=
    (tendsto_order.mp hlim).2 _ (ENNReal.mul_pos (by exact_mod_cast ha.ne') hb.ne')
  obtain ⟨r,hr,hrδ,hratio⟩ : ∃ r : ℝ, 0 < r ∧ r < δ ∧
      ENNReal.ofReal (r ^ d) * A < a * b := by
    have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ ∧
        ENNReal.ofReal (r ^ d) * A < a * b :=
      ((eventually_lt_nhds hδ).and hbound).filter_mono nhdsWithin_le_nhds
    have hboth : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < δ ∧
        ENNReal.ofReal (r ^ d) * A < a * b := by
      filter_upwards [self_mem_nhdsWithin,hh] with r hr hr'
      exact ⟨hr,hr'⟩
    exact hboth.exists
  refine ⟨r,hr,hrδ,?_⟩
  have he : k * Module.finrank ℝ C = Module.finrank ℝ E + d :=
    (Nat.add_sub_of_le hdim.le).symm
  rw [addHaar_closedBall' ν y (mul_nonneg hB (pow_nonneg hr.le _)),
    addHaar_closedBall' μ x hr.le]
  calc
    ENNReal.ofReal ((B * r ^ k) ^ Module.finrank ℝ C) * ν (Metric.closedBall 0 1) =
        ENNReal.ofReal (r ^ Module.finrank ℝ E) * (ENNReal.ofReal (r ^ d) * A) := by
      rw [mul_pow, ← pow_mul, he, pow_add]
      simp only [ENNReal.ofReal_mul (pow_nonneg hB _),
        ENNReal.ofReal_mul (pow_nonneg hr.le _),A]
      ring
    _ ≤ ENNReal.ofReal (r ^ Module.finrank ℝ E) * (a * b) := by gcongr
    _ = a * (ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (Metric.closedBall 0 1)) := by
      dsimp [b]; ring

run_cmd Lean.logInfo "AGY25 POWER_BALL_RATIO_END"

private theorem image_null_of_locally_flat_power {E C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace C] [BorelSpace C]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure C) [ν.IsAddHaarMeasure]
    (k : ℕ) (hdim : Module.finrank ℝ E < k * Module.finrank ℝ C)
    (f : E → C) (s : Set E)
    (hflat : ∀ x ∈ s, ∃ B : ℝ, 0 ≤ B ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ s, dist y x < δ → dist (f y) (f x) ≤ B * (dist y x) ^ k) :
    ν (f '' s) = 0 := by
  suffices hbounded : ∀ R : ℕ, ν (f '' (s ∩ Metric.closedBall 0 R)) = 0 by
    rw [← iUnion_inter_closedBall_nat s (0:E),image_iUnion]
    exact measure_iUnion_null_iff.mpr hbounded
  intro R
  let t := s ∩ Metric.closedBall (0:E) R
  have hfinite : μ t ≠ ⊤ := ne_of_lt ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top)
  apply image_null_of_arbitrarily_small_local_volume_ratio μ ν f t hfinite
  intro a ha x hx δ hδ
  obtain ⟨B,hB,δ₀,hδ₀,hest⟩ := hflat x hx.1
  obtain ⟨r,hr,hrδ,hratio⟩ := small_power_ball_volume_ratio μ ν k hdim B hB a ha
    (min δ δ₀) (lt_min hδ hδ₀) x (f x)
  refine ⟨r,hr,hrδ.trans_le (min_le_left _ _),?_⟩
  refine (measure_mono ?_).trans hratio
  rintro _ ⟨y,hy,rfl⟩
  have hyr : dist y x ≤ r := hy.2
  exact (hest y hy.1.1 (hyr.trans_lt (hrδ.trans_le (min_le_right _ _)))).trans (by gcongr)

run_cmd Lean.logInfo "AGY25 FLAT_POWER_NULL_END"

/- A Taylor bound sufficient for Sard, obtained by iterating the vector-valued
mean value inequality. No factorial is needed in this upper bound. -/
open scoped ContDiff

set_option maxHeartbeats 200000 in
private theorem flat_jets_mean_value_bound {E : Type u} {F : Type (max u v)}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : E → F) (S : Set E) (x : E) (B : ℝ)
    (hk : 0 < k) (hB : 0 ≤ B) (hS : Convex ℝ S) (hx : x ∈ S)
    (hf : ∀ z ∈ S, ContDiffAt ℝ ∞ f z)
    (hjet : ∀ i : ℕ, 0 < i → i < k → iteratedFDeriv ℝ i f x = 0)
    (hbound : ∀ z ∈ S, ‖iteratedFDeriv ℝ k f z‖ ≤ B) :
    ∀ y ∈ S, ‖f y - f x‖ ≤ B * ‖y - x‖ ^ k := by
  induction k generalizing F with
  | zero => omega
  | succ k ih =>
    intro y hy
    cases k with
    | zero =>
      simpa only [Nat.zero_add,pow_one] using hS.norm_image_sub_le_of_norm_fderiv_le (C := B)
        (fun z hz => (hf z hz).differentiableAt (by simp))
        (fun z hz => by
          have hh : ‖iteratedFDeriv ℝ 1 f z‖ ≤ B := hbound z hz
          rwa [norm_iteratedFDeriv_one] at hh) hx hy
    | succ j =>
      have hdf0 : fderiv ℝ f x = 0 := by
        apply norm_eq_zero.mp
        rw [← norm_iteratedFDeriv_one f,hjet 1 (by omega) (by omega),norm_zero]
      have hdfjet (i : ℕ) (hi : 0 < i) (hij : i < j+1) :
          iteratedFDeriv ℝ i (fderiv ℝ f) x = 0 := by
        apply norm_eq_zero.mp
        rw [norm_iteratedFDeriv_fderiv,hjet (i+1) (by omega) (by omega),norm_zero]
      have hdfbound (z : E) (hz : z ∈ S) :
          ‖iteratedFDeriv ℝ (j+1) (fderiv ℝ f) z‖ ≤ B := by
        rw [norm_iteratedFDeriv_fderiv]
        exact hbound z hz
      have hpow := ih (fderiv ℝ f) (by omega)
        (fun z hz => (hf z hz).fderiv_right (by simp)) hdfjet hdfbound
      have hdflocal (z : E) (hz : z ∈ S) :
          ‖fderiv ℝ f z‖ ≤ B * ‖z-x‖ ^ (j+1) := by
        have hh := hpow z hz
        simpa only [hdf0,sub_zero] using hh
      have hseg : segment ℝ x y ⊆ S := hS.segment_subset hx hy
      have hnorm (z : E) (hz : z ∈ segment ℝ x y) : ‖z-x‖ ≤ ‖y-x‖ := by
        have hball := (convex_closedBall x ‖y-x‖).segment_subset
          (by simp) (show y ∈ closedBall x ‖y-x‖ from by simp [dist_eq_norm]) hz
        simpa only [mem_closedBall,dist_eq_norm] using hball
      have hh := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (C := B * ‖y-x‖ ^ (j+1))
        (fun z hz => (hf z (hseg hz)).differentiableAt (by simp))
        (fun z hz => (hdflocal z (hseg hz)).trans (by gcongr; exact hnorm z hz))
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      simpa only [pow_succ,mul_assoc] using hh

run_cmd Lean.logInfo "AGY25 FLAT_JET_MEAN_VALUE_END"

private theorem local_power_bound_of_flat_jets {E : Type u} {F : Type (max u v)}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (hk : 0 < k) (f : E → F) (U : Set E)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (x : E) (hx : x ∈ U)
    (hjet : ∀ i : ℕ, 0 < i → i < k → iteratedFDeriv ℝ i f x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y : E, dist y x < δ → dist (f y) (f x) ≤ B * (dist y x) ^ k := by
  let B := ‖iteratedFDeriv ℝ k f x‖ + 1
  have hc := (hf.contDiffAt (hU.mem_nhds hx)).continuousAt_iteratedFDeriv (k := k) (by simp)
  have he : {z : E | z ∈ U ∧ ‖iteratedFDeriv ℝ k f z‖ < B} ∈ 𝓝 x :=
    inter_mem (hU.mem_nhds hx) (hc.norm.eventually_lt_const (by dsimp [B]; linarith))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨B,by dsimp [B]; positivity,δ,hδ,?_⟩
  intro y hy
  have hy' : y ∈ ball x δ := hy
  have hloc := flat_jets_mean_value_bound k f (ball x δ) x B hk
    (by dsimp [B]; positivity) (convex_ball x δ) (mem_ball_self hδ)
    (fun z hz => hf.contDiffAt (hU.mem_nhds (hsmall hz).1)) hjet
    (fun z hz => (hsmall hz).2.le) y hy'
  simpa only [dist_eq_norm] using hloc

theorem image_null_of_sufficiently_many_vanishing_jets
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n k : ℕ) (hk : 0 < k) (hdim : Module.finrank ℝ E < k*n)
    (U : Set E) (f : E → EuclideanSpace ℝ (Fin n)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) :
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (f '' {x ∈ U | ∀ i : ℕ, 0 < i → i < k → iteratedFDeriv ℝ i f x = 0}) = 0 := by
  borelize E
  let μ := (Module.finBasis ℝ E).addHaar
  apply image_null_of_locally_flat_power μ volume k (by simpa using hdim)
  intro x hx
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] ULift.{u} (EuclideanSpace ℝ (Fin n)) :=
    (LinearIsometryEquiv.ulift ℝ _).symm
  let fl : E → ULift.{u} (EuclideanSpace ℝ (Fin n)) := e ∘ f
  have hfl : ContDiffOn ℝ ∞ fl U := e.toContinuousLinearEquiv.contDiff.comp_contDiffOn hf
  have hj (i : ℕ) (hi : 0 < i) (hik : i < k) : iteratedFDeriv ℝ i fl x = 0 := by
    apply norm_eq_zero.mp
    rw [show ‖iteratedFDeriv ℝ i fl x‖ = ‖iteratedFDeriv ℝ i f x‖ from
      e.toLinearIsometry.norm_iteratedFDeriv_comp_left (hf.contDiffAt (hU.mem_nhds hx.1)) (by simp)]
    rw [hx.2 i hi hik,norm_zero]
  obtain ⟨B,hB,δ,hδ,hest⟩ := local_power_bound_of_flat_jets k hk fl U hU hfl x hx.1 hj
  refine ⟨B,hB,δ,hδ,?_⟩
  intro y _ hy
  simpa only [fl,Function.comp_apply,e.dist_map] using hest y hy

run_cmd Lean.logInfo "AGY25 FINITE_FLAT_JETS_NULL_END"

private theorem smooth_inverse_chart {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (x : E) (hx : x ∈ U) (D : E ≃L[ℝ] F) (hD : HasFDerivAt f (D : E →L[ℝ] F) x) :
    ∃ e : OpenPartialHomeomorph E F,
      (e : E → F) = f ∧ x ∈ e.source ∧ e.source ⊆ U ∧
      ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y ∧
        ∃ R : F ≃L[ℝ] E, HasFDerivAt e.symm (R : F →L[ℝ] E) y := by
  have hfx := hf.contDiffAt (hU.mem_nhds hx)
  let e₀ := hfx.toOpenPartialHomeomorph f hD (by simp)
  let T : Set E := {z ∈ U | (fderiv ℝ f z).IsInvertible}
  have hT : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hc := (hf.contDiffAt (hU.mem_nhds hz.1)).continuousAt_fderiv (by simp)
    filter_upwards [hU.mem_nhds hz.1,hc.tendsto.eventually hz.2.eventually_nhds] with w hw hi
    exact ⟨hw,hi⟩
  have hxT : x ∈ T := ⟨hx,by rw [hD.fderiv]; exact ⟨D,rfl⟩⟩
  let e := e₀.restrOpen T hT
  have he : (e : E → F) = f := rfl
  have hsrc : e.source = e₀.source ∩ T := e₀.restrOpen_source T hT
  have hsrcU : e.source ⊆ U := fun z hz => ((hsrc ▸ hz).2).1
  refine ⟨e,he,?_,hsrcU,?_⟩
  · rw [hsrc]
    exact ⟨hfx.mem_toOpenPartialHomeomorph_source hD (by simp),hxT⟩
  · intro y hy
    have hys : e.symm y ∈ e.source := e.map_target hy
    obtain ⟨A,hA⟩ := (hsrc ▸ hys).2.2
    have hsm := hf.contDiffAt (hU.mem_nhds (hsrcU hys))
    have hder : HasFDerivAt e (A : E →L[ℝ] F) (e.symm y) := by
      rw [he,hA]
      exact hsm.differentiableAt (by simp) |>.hasFDerivAt
    exact ⟨e.contDiffAt_symm hy hder (by simpa only [he] using hsm),
      A.symm,e.hasFDerivAt_symm hy hder⟩

private theorem scalar_submersion_coordinate {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H : E → ℝ) (U : Set E) (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (x : E) (hx : x ∈ U) (D : E →L[ℝ] ℝ) (hD : HasFDerivAt H D x) (hne : D ≠ 0) :
    ∃ e : OpenPartialHomeomorph E (ℝ × D.ker),
      x ∈ e.source ∧ e.source ⊆ U ∧ e x = 0 ∧
      (∀ z : E, (e z).1 = H z - H x) ∧
      ∀ q ∈ e.target, ContDiffAt ℝ ∞ e.symm q ∧
        ∃ R : (ℝ × D.ker) ≃L[ℝ] E,
          HasFDerivAt e.symm (R : (ℝ × D.ker) →L[ℝ] E) q := by
  classical
  obtain ⟨v,hv⟩ : ∃ v : E, D v ≠ 0 := by
    by_contra hn
    apply hne
    ext v
    exact not_not.mp (fun hv => hn ⟨v,hv⟩)
  let J : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight ((D v)⁻¹ • v)
  have hr : Function.RightInverse J D := by
    intro r
    simp only [J,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_eq_mul,inv_mul_cancel₀ hv,mul_one]
  let A := ContinuousLinearEquiv.equivOfRightInverse D J hr
  let π : E →L[ℝ] D.ker := (ContinuousLinearMap.snd ℝ ℝ D.ker).comp A.toContinuousLinearMap
  let Φ : E → ℝ × D.ker := fun z => (H z-H x,π (z-x))
  have hΦ : ContDiffOn ℝ ∞ Φ U := (hH.sub contDiffOn_const).prodMk
    (π.contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const))
  have hΦD : HasFDerivAt Φ (A : E →L[ℝ] (ℝ × D.ker)) x := by
    have hh := (hD.sub_const (H x)).prodMk
      (π.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
    convert hh using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro z
      apply Prod.ext <;> rfl
  obtain ⟨e,he,hxe,hsub,hinv⟩ := smooth_inverse_chart Φ U hU hΦ x hx A hΦD
  refine ⟨e,hxe,hsub,?_,?_,hinv⟩
  · rw [he]
    simp [Φ]
  · intro z
    rw [he]

run_cmd Lean.logInfo "AGY25 SCALAR_SUBMERSION_COORDINATE_END"

private theorem image_null_of_local_null_images {X Z : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace Z]
    (ν : Measure Z) (f : X → Z) (s : Set X)
    (hloc : ∀ x ∈ s, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ν (f '' (s ∩ N)) = 0) :
    ν (f '' s) = 0 := by
  classical
  choose N hN hxN hnull using fun x : s => hloc x x.2
  have hcover : s ⊆ ⋃ x : s, N x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxN ⟨x,hx⟩⟩
  obtain ⟨t,ht,htcover⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover N hN hcover
  apply measure_mono_null (t := ⋃ x ∈ t, f '' (s ∩ N x))
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (htcover hx)
    exact mem_iUnion₂.mpr ⟨i,hi,⟨x,⟨hx,hxi⟩,rfl⟩⟩
  · exact (measure_biUnion_null_iff ht).mpr (fun i _ => hnull i)

private def FiniteSardBelow (m : ℕ) : Prop :=
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E < m → ∀ (n : ℕ) (U : Set E)
        (f : E → EuclideanSpace ℝ (Fin n)), IsOpen U → ContDiffOn ℝ ∞ f U →
        volume (f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}) = 0

private theorem local_hypersurface_critical_image_null
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ih : FiniteSardBelow.{u} (Module.finrank ℝ E))
    (n : ℕ) (hn : 0 < n) (U : Set E) (hU : IsOpen U)
    (f : E → EuclideanSpace ℝ (Fin n)) (hf : ContDiffOn ℝ ∞ f U)
    (H : E → ℝ) (hH : ContDiffOn ℝ ∞ H U) (x : E) (hx : x ∈ U)
    (D : E →L[ℝ] ℝ) (hD : HasFDerivAt H D x) (hne : D ≠ 0)
    (s : Set E) (hlevel : ∀ y ∈ s, H y = H x)
    (hcrit : ∀ y ∈ s, fderiv ℝ f y = 0) :
    ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ volume (f '' (s ∩ N)) = 0 := by
  classical
  let C := EuclideanSpace ℝ (Fin n)
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨e,hxe,hsub,hex0,hefirst,hinv⟩ := scalar_submersion_coordinate H U hU hH x hx D hD hne
  let K := D.ker
  let j : K →L[ℝ] (ℝ × K) := ContinuousLinearMap.inr ℝ ℝ K
  let W : Set K := j ⁻¹' e.target
  let ψ : K → E := e.symm ∘ j
  have hW : IsOpen W := e.open_target.preimage j.continuous
  have hψ (k : K) (hk : k ∈ W) : ContDiffAt ℝ ∞ ψ k :=
    (hinv (j k) hk).1.comp k j.contDiff.contDiffAt
  have hψU (k : K) (hk : k ∈ W) : ψ k ∈ U := hsub (e.map_target hk)
  have hsm : ContDiffOn ℝ ∞ (f ∘ ψ) W := fun k hk =>
    ((hf.contDiffAt (hU.mem_nhds (hψU k hk))).comp k (hψ k hk)).contDiffWithinAt
  have hneker : D.ker ≠ ⊤ := by
    intro ht
    apply hne
    apply ContinuousLinearMap.ext
    intro v
    exact (show v ∈ D.ker by rw [ht]; trivial)
  have hdim : Module.finrank ℝ K < Module.finrank ℝ E := Submodule.finrank_lt hneker
  have hnull := ih K hdim n W (f ∘ ψ) hW hsm
  refine ⟨e.source,e.open_source,hxe,measure_mono_null ?_ hnull⟩
  rintro _ ⟨y,hy,rfl⟩
  have hfy : (e y).1 = 0 := by rw [hefirst,hlevel y hy.1,sub_self]
  let k : K := (e y).2
  have heyk : e y = j k := by ext <;> simp [j,k,hfy]
  have hk : k ∈ W := by
    change j k ∈ e.target
    rw [← heyk]
    exact e.map_source hy.2
  have hψy : ψ k = y := by
    change e.symm (j k) = y
    rw [← heyk]
    exact e.left_inv hy.2
  have hdf : HasFDerivAt f (0 : E →L[ℝ] C) (ψ k) := by
    rw [hψy, ← hcrit y hy.1]
    exact (hf.contDiffAt (hU.mem_nhds (hsub hy.2))).differentiableAt (by simp) |>.hasFDerivAt
  have hzero : fderiv ℝ (f ∘ ψ) k = 0 := by
    simpa only [ContinuousLinearMap.zero_comp] using
      (hdf.comp k ((hψ k hk).differentiableAt (by simp)).hasFDerivAt).fderiv
  refine ⟨k,⟨hk,?_⟩,by simp only [Function.comp_apply,hψy]⟩
  rw [hzero]
  intro hs
  obtain ⟨z,hz⟩ := exists_ne (0:C)
  obtain ⟨v,hv⟩ := hs z
  exact hz (by simpa using hv.symm)

run_cmd Lean.logInfo "AGY25 HYPERSURFACE_REDUCTION_END"

private theorem critical_jet_stratum_null
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ih : FiniteSardBelow.{u} (Module.finrank ℝ E))
    (n : ℕ) (hn : 0 < n) (U : Set E) (hU : IsOpen U)
    (f : E → EuclideanSpace ℝ (Fin n)) (hf : ContDiffOn ℝ ∞ f U)
    (j : ℕ) (hj : 0 < j) :
    volume (f '' {x ∈ U | (∀ i : ℕ, 0 < i → i ≤ j → iteratedFDeriv ℝ i f x = 0) ∧
      iteratedFDeriv ℝ (j+1) f x ≠ 0}) = 0 := by
  classical
  let s := {x ∈ U | (∀ i : ℕ, 0 < i → i ≤ j → iteratedFDeriv ℝ i f x = 0) ∧
    iteratedFDeriv ℝ (j+1) f x ≠ 0}
  apply image_null_of_local_null_images volume f s
  intro x hx
  let G := iteratedFDeriv ℝ j f
  have hG (z : E) (hz : z ∈ U) : ContDiffAt ℝ ∞ G z :=
    (hf.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right (by simp)
  have hDG : fderiv ℝ G x ≠ 0 := by
    intro hzero
    have hh : ‖iteratedFDeriv ℝ (j+1) f x‖ = 0 := by
      calc
        ‖iteratedFDeriv ℝ (j+1) f x‖ = ‖fderiv ℝ G x‖ := norm_fderiv_iteratedFDeriv.symm
        _ = ‖(0 : E →L[ℝ] (E [×j]→L[ℝ] EuclideanSpace ℝ (Fin n)))‖ := congrArg norm hzero
        _ = 0 := ContinuousLinearMap.opNorm_zero
    exact hx.2.2 (norm_eq_zero.mp hh)
  obtain ⟨v,hv⟩ : ∃ v : E, (fderiv ℝ G x) v ≠ 0 := by
    by_contra hn
    apply hDG
    apply ContinuousLinearMap.ext
    intro v
    exact not_not.mp (fun hv => hn ⟨v,hv⟩)
  obtain ⟨ell,hell,heval⟩ := exists_dual_vector ℝ ((fderiv ℝ G x) v) (norm_ne_zero_iff.mpr hv)
  let H : E → ℝ := ell ∘ G
  let D : E →L[ℝ] ℝ := ell.comp (fderiv ℝ G x)
  have hH : ContDiffOn ℝ ∞ H U := fun z hz =>
    (ell.contDiff.contDiffAt.comp z (hG z hz)).contDiffWithinAt
  have hD : HasFDerivAt H D x :=
    ell.hasFDerivAt.comp x ((hG x hx.1).differentiableAt (by simp)).hasFDerivAt
  have hne : D ≠ 0 := by
    intro hd
    have hh : ell ((fderiv ℝ G x) v) = 0 := DFunLike.congr_fun hd v
    exact (norm_ne_zero_iff.mpr hv) (heval.symm.trans hh)
  have hlevel : ∀ y ∈ s, H y = H x := by
    intro y hy
    simp only [H,Function.comp_apply,G,hy.2.1 j hj le_rfl,hx.2.1 j hj le_rfl,map_zero]
  have hcrit : ∀ y ∈ s, fderiv ℝ f y = 0 := by
    intro y hy
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_one f,hy.2.1 1 (by omega) (by omega),norm_zero]
  exact local_hypersurface_critical_image_null E ih n hn U hU f hf H hH x hx.1 D hD hne s hlevel hcrit

private theorem zero_derivative_critical_image_null
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ih : FiniteSardBelow.{u} (Module.finrank ℝ E))
    (n : ℕ) (hn : 0 < n) (U : Set E) (hU : IsOpen U)
    (f : E → EuclideanSpace ℝ (Fin n)) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x ∈ U | fderiv ℝ f x = 0}) = 0 := by
  classical
  let k := Module.finrank ℝ E + 1
  let flat := {x ∈ U | ∀ i : ℕ, 0 < i → i < k → iteratedFDeriv ℝ i f x = 0}
  let strata : ℕ → Set E := fun j => {x ∈ U |
    (∀ i : ℕ, 0 < i → i ≤ j+1 → iteratedFDeriv ℝ i f x = 0) ∧
      iteratedFDeriv ℝ ((j+1)+1) f x ≠ 0}
  have hflat : volume (f '' flat) = 0 :=
    image_null_of_sufficiently_many_vanishing_jets E n k (by dsimp [k]; omega)
      (by dsimp [k]; nlinarith) U f hU hf
  have hstrata (j : ℕ) : volume (f '' strata j) = 0 :=
    critical_jet_stratum_null E ih n hn U hU f hf (j+1) (by omega)
  apply measure_mono_null (t := f '' flat ∪ ⋃ j : ℕ, f '' strata j)
  · rintro _ ⟨x,hx,rfl⟩
    by_cases hfl : x ∈ flat
    · exact Or.inl ⟨x,hfl,rfl⟩
    · have hex : ∃ i : ℕ, 0 < i ∧ iteratedFDeriv ℝ i f x ≠ 0 := by
        by_contra hno
        apply hfl
        exact ⟨hx.1,fun i hi _ => not_not.mp (fun hni => hno ⟨i,hi,hni⟩)⟩
      let i := Nat.find hex
      have hi : 0 < i ∧ iteratedFDeriv ℝ i f x ≠ 0 := Nat.find_spec hex
      have hilow : 2 ≤ i := by
        have hi1 : i ≠ 1 := by
          intro heq
          apply hi.2
          apply norm_eq_zero.mp
          rw [heq,norm_iteratedFDeriv_one,hx.2,norm_zero]
        dsimp [i]
        omega
      have hprev (a : ℕ) (ha : 0 < a) (hai : a < i) : iteratedFDeriv ℝ a f x = 0 := by
        have hh := Nat.find_min hex hai
        exact not_not.mp (fun hnz => hh ⟨ha,hnz⟩)
      refine Or.inr (mem_iUnion.mpr ⟨i-2,x,?_,rfl⟩)
      refine ⟨hx.1,fun a ha hai => hprev a ha (by omega),?_⟩
      have hidx : ((i-2)+1)+1 = i := by omega
      change iteratedFDeriv ℝ ((i-2)+1+1) f x ≠ 0
      rw [hidx]
      exact hi.2
  · exact measure_union_null hflat (measure_iUnion_null_iff.mpr hstrata)

run_cmd Lean.logInfo "AGY25 ZERO_DERIVATIVE_STRATA_END"

private theorem euclidean_coordinate_product (n : ℕ) (i : Fin (n+1)) :
    ∃ e : EuclideanSpace ℝ (Fin (n+1)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)),
      MeasurePreserving e ∧ ∀ z, (e z).1 = z i := by
  let e₀ : (Fin (n+1) → ℝ) ≃ₗ[ℝ] (ℝ × (Fin n → ℝ)) :=
    { (Fin.insertNthEquiv (fun _ : Fin (n+1) => ℝ) i).symm with
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; rfl }
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).trans
    (e₀.toContinuousLinearEquiv.trans
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm))
  refine ⟨e,?_,fun z => rfl⟩
  have h₁ := PiLp.volume_preserving_ofLp (Fin (n+1))
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have h₃ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin n))
  exact h₃.comp (h₂.comp h₁)

run_cmd Lean.logInfo "AGY25 TARGET_COORDINATE_PRODUCT_END"

private theorem triangular_surjectivity {K C : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (D : (ℝ × K) →L[ℝ] (ℝ × C)) (hfirst : ∀ z, (D z).1 = z.1) :
    Function.Surjective D ↔ Function.Surjective
      ((ContinuousLinearMap.snd ℝ ℝ C).comp (D.comp (ContinuousLinearMap.inr ℝ ℝ K))) := by
  constructor
  · intro hs c
    obtain ⟨z,hz⟩ := hs (0,c)
    have hz0 : z.1 = 0 := (hfirst z).symm.trans (congrArg Prod.fst hz)
    refine ⟨z.2,?_⟩
    change (D (0,z.2)).2 = c
    have heq : (0,z.2) = z := Prod.ext hz0.symm rfl
    rw [heq,hz]
  · intro hs z
    obtain ⟨k,hk⟩ := hs (z.2-(D (z.1,0)).2)
    refine ⟨(z.1,k),?_⟩
    apply Prod.ext
    · exact hfirst _
    · have hadd : D (z.1,k) = D (z.1,0) + D (0,k) := by
        rw [← map_add]; simp only [Prod.mk_add_mk,add_zero,zero_add]
      rw [hadd]
      change (D (z.1,0)).2 + (D (0,k)).2 = z.2
      change (D (0,k)).2 = z.2-(D (z.1,0)).2 at hk
      rw [hk]
      abel

private theorem compact_triangular_critical_image_null
    (m : ℕ) (ih : FiniteSardBelow.{u} m)
    (K : Type u) [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (hdim : Module.finrank ℝ K < m) (n : ℕ)
    (G : (ℝ × K) → (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × K)) (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (b : ℝ) (hfirst : ∀ z ∈ Ω, (G z).1 = z.1 + b)
    (S : Set (ℝ × K)) (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (hcrit : ∀ z ∈ S, ¬ Function.Surjective (fderiv ℝ G z)) :
    volume (G '' S) = 0 := by
  let C := EuclideanSpace ℝ (Fin n)
  have him : IsCompact (G '' S) := hS.image_of_continuousOn (hG.continuousOn.mono hSΩ)
  change (volume : Measure ℝ).prod (volume : Measure C) (G '' S) = 0
  apply (measure_prod_null him.measurableSet).mpr
  apply Filter.Eventually.of_forall
  intro t
  let jt : K → ℝ × K := fun k => (t-b,k)
  let W := jt ⁻¹' Ω
  let f : K → C := fun k => (G (jt k)).2
  have hW : IsOpen W := hΩ.preimage (by fun_prop)
  have hf : ContDiffOn ℝ ∞ f W := contDiffOn_snd.comp
    (hG.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hk => hk)) (fun _ _ => mem_univ _)
  have hnull := ih K hdim n W f hW hf
  apply measure_mono_null (t := f '' {k ∈ W | ¬ Function.Surjective (fderiv ℝ f k)}) ?_ hnull
  rintro c ⟨z,hz,heq⟩
  have hzΩ := hSΩ hz
  have hzt : z.1 = t-b := by
    have hh := congrArg Prod.fst heq
    rw [hfirst z hzΩ] at hh
    linarith
  have hzj : jt z.2 = z := Prod.ext hzt.symm rfl
  have hzW : z.2 ∈ W := by change jt z.2 ∈ Ω; rw [hzj]; exact hzΩ
  refine ⟨z.2,⟨hzW,?_⟩,?_⟩
  · have hGD := (hG.contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by simp) |>.hasFDerivAt
    have hfst : ∀ w, ((fderiv ℝ G z) w).1 = w.1 := by
      have he : (fun a => (G a).1) =ᶠ[𝓝 z] (fun a : ℝ × K => a.1+b) := by
        filter_upwards [hΩ.mem_nhds hzΩ] with a ha
        exact hfirst a ha
      have hd := ((ContinuousLinearMap.fst ℝ ℝ C).hasFDerivAt.comp z hGD).congr_of_eventuallyEq he.symm
      have heq := hd.unique (hasFDerivAt_fst.add_const b)
      intro w
      exact DFunLike.congr_fun heq w
    have hdf : fderiv ℝ f z.2 =
        (ContinuousLinearMap.snd ℝ ℝ C).comp
          ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ K)) := by
      have hgd : HasFDerivAt G (fderiv ℝ G z) (jt z.2) := by rw [hzj]; exact hGD
      exact ((ContinuousLinearMap.snd ℝ ℝ C).hasFDerivAt.comp z.2
        (hgd.comp z.2 ((hasFDerivAt_const (t-b) z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2)))).fderiv
    rw [hdf]
    exact fun hs => hcrit z hz ((triangular_surjectivity _ hfst).mpr hs)
  · change (G (jt z.2)).2 = c
    rw [hzj]
    exact congrArg Prod.snd heq

run_cmd Lean.logInfo "AGY25 COMPACT_TRIANGULAR_FUBINI_END"

private theorem compact_critical_cutoff {E C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (f : E → C) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (Q : Set E) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    IsCompact {x ∈ Q | ¬ Function.Surjective (fderiv ℝ f x)} := by
  have hc : ContinuousOn (fderiv ℝ f) Q := fun x hx =>
    ((hf.contDiffAt (hU.mem_nhds (hQU hx))).continuousAt_fderiv (by simp)).continuousWithinAt
  have hclosed := hc.preimage_isClosed_of_isClosed hQ.isClosed
    isOpen_surjective_to_finite.isClosed_compl
  exact hQ.of_isClosed_subset hclosed inter_subset_left

private theorem local_nonzero_derivative_critical_image_null
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ih : FiniteSardBelow.{u} (Module.finrank ℝ E))
    (n : ℕ) (U : Set E) (hU : IsOpen U)
    (f : E → EuclideanSpace ℝ (Fin (n+1))) (hf : ContDiffOn ℝ ∞ f U)
    (x : E) (hx : x ∈ U) (i : Fin (n+1))
    (hcoordinate : (fderiv ℝ (fun z => f z i) x) ≠ 0) :
    ∃ N : Set E, IsOpen N ∧ x ∈ N ∧
      volume (f '' ({z ∈ U | ¬ Function.Surjective (fderiv ℝ f z)} ∩ N)) = 0 := by
  classical
  let C := EuclideanSpace ℝ (Fin (n+1))
  let C' := EuclideanSpace ℝ (Fin n)
  obtain ⟨ρ,hρ,hrfirst⟩ := euclidean_coordinate_product n i
  let H : E → ℝ := fun z => (ρ (f z)).1
  have hH : ContDiffOn ℝ ∞ H U :=
    contDiffOn_fst.comp (ρ.contDiff.comp_contDiffOn hf) (fun _ _ => mem_univ _)
  let D := fderiv ℝ H x
  have hD : HasFDerivAt H D x :=
    (hH.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have hne : D ≠ 0 := by
    have heq : H = (fun z => f z i) := funext (fun z => hrfirst (f z))
    simpa only [D,heq] using hcoordinate
  obtain ⟨e,hxe,hsrc,hex0,hefirst,hinv⟩ := scalar_submersion_coordinate H U hU hH x hx D hD hne
  let K := D.ker
  have hdim : Module.finrank ℝ K < Module.finrank ℝ E := Submodule.finrank_lt (by
    intro ht
    apply hne
    apply ContinuousLinearMap.ext
    intro v
    exact (show v ∈ K by rw [ht]; trivial))
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds hxe)
  let Q : Set E := {y ∈ closedBall x r | ¬ Function.Surjective (fderiv ℝ f y)}
  have hQc : IsCompact Q := compact_critical_cutoff f U hU hf (closedBall x r)
    (isCompact_closedBall x r) (fun y hy => hsrc (hball hy))
  have hQsrc : Q ⊆ e.source := fun y hy => hball hy.1
  let T : Set (ℝ × K) := e '' Q
  have hTc : IsCompact T := hQc.image_of_continuousOn (e.continuousOn.mono hQsrc)
  have hTΩ : T ⊆ e.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_source (hQsrc hy)
  let G : (ℝ × K) → (ℝ × C') := fun z => ρ (f (e.symm z))
  have hG : ContDiffOn ℝ ∞ G e.target := by
    intro z hz
    exact (ρ.contDiff.contDiffAt.comp z
      ((hf.contDiffAt (hU.mem_nhds (hsrc (e.map_target hz)))).comp z (hinv z hz).1)).contDiffWithinAt
  have hGfirst (z : ℝ × K) (hz : z ∈ e.target) : (G z).1 = z.1 + H x := by
    have hh := hefirst (e.symm z)
    rw [e.right_inv hz] at hh
    change z.1 = H (e.symm z) - H x at hh
    change H (e.symm z) = z.1 + H x
    linarith
  have hGcrit (z : ℝ × K) (hz : z ∈ T) : ¬ Function.Surjective (fderiv ℝ G z) := by
    obtain ⟨y,hy,rfl⟩ := hz
    have hys := hQsrc hy
    have hyt := e.map_source hys
    obtain ⟨R,hR⟩ := (hinv (e y) hyt).2
    have hFD : HasFDerivAt f (fderiv ℝ f y) (e.symm (e y)) := by
      rw [e.left_inv hys]
      exact (hf.contDiffAt (hU.mem_nhds (hsrc hys))).differentiableAt (by simp) |>.hasFDerivAt
    have hdG := ρ.hasFDerivAt.comp (e y) (hFD.comp (e y) hR)
    have hdeq := hdG.fderiv
    change fderiv ℝ G (e y) = _ at hdeq
    intro hs
    rw [hdeq] at hs
    change Function.Surjective (ρ ∘ ((fderiv ℝ f y) ∘ R)) at hs
    exact hy.2 (hs.of_comp_left ρ.injective).of_comp
  have hnull := compact_triangular_critical_image_null (Module.finrank ℝ E) ih K hdim n
    G e.target e.open_target hG (H x) hGfirst T hTc hTΩ hGcrit
  have hpull := hρ.quasiMeasurePreserving.preimage_null hnull
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,measure_mono_null ?_ hpull⟩
  rintro _ ⟨y,hy,rfl⟩
  have hyQ : y ∈ Q := ⟨ball_subset_closedBall hy.2,hy.1.2⟩
  refine ⟨e y,⟨y,hyQ,rfl⟩,?_⟩
  change ρ (f (e.symm (e y))) = ρ (f y)
  rw [e.left_inv (hQsrc hyQ)]

run_cmd Lean.logInfo "AGY25 NONZERO_RANK_LOCAL_REDUCTION_END"

private theorem finite_smooth_sard_in_dimension (m : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = m → ∀ (n : ℕ) (U : Set E)
        (f : E → EuclideanSpace ℝ (Fin n)), IsOpen U → ContDiffOn ℝ ∞ f U →
        volume (f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro E _ _ _ hdim n U f hU hf
    have hbelow : FiniteSardBelow.{u} (Module.finrank ℝ E) := by
      intro Z _ _ _ hZ n W g hW hg
      exact ih (Module.finrank ℝ Z) (by rw [← hdim]; exact hZ) Z rfl n W g hW hg
    cases n with
    | zero => exact finite_smooth_critical_values_null_in_zero_target_dimension E U f
    | succ n =>
      have hzero := zero_derivative_critical_image_null E hbelow (n+1) (by omega) U hU f hf
      let positive := {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0}
      have hpos : volume (f '' positive) = 0 := by
        apply image_null_of_local_null_images volume f positive
        intro x hx
        have hex : ∃ i : Fin (n+1), fderiv ℝ (fun z => f z i) x ≠ 0 := by
          by_contra hn
          apply hx.2.2
          apply ContinuousLinearMap.ext
          intro v
          apply PiLp.ext
          intro i
          have hdi : fderiv ℝ (fun z => f z i) x = 0 :=
            not_not.mp (fun hi => hn ⟨i,hi⟩)
          let ell : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj i).comp
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).toContinuousLinearMap
          have hfd := (hf.contDiffAt (hU.mem_nhds hx.1)).differentiableAt (by simp) |>.hasFDerivAt
          have hscalar : HasFDerivAt (fun z => f z i) (ell.comp (fderiv ℝ f x)) x :=
            ell.hasFDerivAt.comp x hfd
          have heval := DFunLike.congr_fun (hscalar.fderiv.symm.trans hdi) v
          exact heval
        obtain ⟨i,hi⟩ := hex
        obtain ⟨N,hN,hxN,hnull⟩ := local_nonzero_derivative_critical_image_null E hbelow n U hU f hf x hx.1 i hi
        refine ⟨N,hN,hxN,measure_mono_null (image_mono ?_) hnull⟩
        intro y hy
        exact ⟨⟨hy.1.1,hy.1.2.1⟩,hy.2⟩
      apply measure_mono_null (t := f '' {x ∈ U | fderiv ℝ f x = 0} ∪ f '' positive)
      · rintro _ ⟨x,hx,rfl⟩
        by_cases hdf : fderiv ℝ f x = 0
        · exact Or.inl ⟨x,⟨hx.1,hdf⟩,rfl⟩
        · exact Or.inr ⟨x,⟨hx.1,hx.2,hdf⟩,rfl⟩
      · exact measure_union_null hzero hpos

theorem finite_smooth_critical_values_are_null_in_the_original_direction_coordinates :
    finite_smooth_critical_values_are_null_in_the_original_direction_coordinatesExpected.{u} := by
  intro E _ _ _ n C U f hU hf
  exact finite_smooth_sard_in_dimension (Module.finrank ℝ E) E rfl n U f hU hf

theorem original_relative_asd_finite_parameter_graph_has_dense_open_regularity_on_each_inner_box :
    original_relative_asd_finite_parameter_graph_has_dense_open_regularity_on_each_inner_boxExpected.{u,v} :=
  original_relative_inner_box_regularity_of_finite_sard
    finite_smooth_critical_values_are_null_in_the_original_direction_coordinates

run_cmd Lean.logInfo "AGY25 FULL_FINITE_SARD_AND_LOCAL_ASD_END"
run_cmd Lean.logInfo "SOURCE_EOF"
end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeSardBaire
