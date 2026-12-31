import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
import KnotHolonomy.ProofExecution20261113.OriginalStageCocyclesReachTheirActualCommonPolarBundle

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalExhaustedStagesSupplyTheirActualCommonHomInput

universe u v
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixRep onAmbient)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit OverlapWindowLimitOf)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (ActualCocycle SupportedCutoffs)
open OriginalStageCocyclesReachTheirActualCommonPolarBundle (ActualStageOverlapLimits)

def ExpectedActualCompactSetsEnterTheirSameExhaustionInterior : Prop :=
  ∀ (W C : Set E4) (K : ℕ → Set E4),
    IsActualOverlapCompactExhaustion W K → IsCompact C → C ⊆ W →
    ∃ m, C ⊆ interior (K m)

def ExpectedActualStageRepresentativesAgreeOnTheirSameOpenIntersection : Prop :=
  ∀ (W C K L : Set E4) (h : E4 → Matrix2) (f : K →ᵇ Matrix2) (g : L →ᵇ Matrix2),
    IsOpen W → IsOpen C → C ⊆ W → C ⊆ interior K ∩ interior L →
    MatrixRep K h f → MatrixRep L h g → EqOn (onAmbient f) (onAmbient g) C

def ExpectedActualExhaustedStageRowsGiveTheirSameContinuousReads : Prop :=
  ∀ (W : Set E4) (K : ℕ → Set E4) (h : ℕ → E4 → Matrix2)
    (D : ℕ → Fin 4 → E4 → Matrix2) (L : (m : ℕ) → OverlapWindowLimit (K m))
    (H : E4 → Matrix2) (DL : Fin 4 → E4 → Matrix2),
    IsOpen W → IsActualOverlapCompactExhaustion W K →
    (∀ m, OverlapWindowLimitOf h D (L m)) →
    (∀ m, EqOn (onAmbient (L m).value) H (interior (K m))) →
    (∀ m i, EqOn (onAmbient ((L m).firstValue i)) (DL i) (interior (K m))) →
    ∃ (g : ℕ → E4 → Matrix2) (dg : ℕ → Fin 4 → E4 → Matrix2),
      (∀ n, ContinuousOn (g n) W ∧ (∀ i, ContinuousOn (dg n i) W) ∧
        g n =ᵐ[(volume : Measure E4).restrict W] h n ∧
        ∀ i, dg n i =ᵐ[(volume : Measure E4).restrict W] D n i) ∧
      (∀ n m, EqOn (g n) (onAmbient ((L m).rep n)) (interior (K m)) ∧
        ∀ i, EqOn (dg n i) (onAmbient ((L m).firstRep n i)) (interior (K m))) ∧
      (∀ C, IsCompact C → C ⊆ W → TendstoUniformlyOn g H atTop C ∧
        ∀ i, TendstoUniformlyOn (fun n => dg n i) (DL i) atTop C) ∧
      ∀ n, ContinuousOn (h n) W → EqOn (g n) (h n) W

def ExpectedActualContinuousStageReadKeepsItsOriginalSU2Values : Prop :=
  ∀ (W : Set E4) (h : E4 → SU2) (g : E4 → Matrix2),
    IsOpen W → ContinuousOn g W → g =ᵐ[(volume : Measure E4).restrict W] (fun x => (h x : Matrix2)) →
    ∃ k : E4 → SU2, (∀ x ∈ W, (k x : Matrix2) = g x) ∧
      ContinuousOn (fun x => (k x : Matrix2)) W ∧
      (fun x => (k x : Matrix2)) =ᵐ[(volume : Measure E4).restrict W] (fun x => (h x : Matrix2)) ∧
      (ContinuousOn (fun x => (h x : Matrix2)) W → EqOn k h W)

def ExpectedActualLocalStageReadsReturnToTheirSamePhysicalWindow : Prop :=
  ∀ (U : Set E4) (φ : E4 ≃ₜ E4) (f : ℕ → E4 → Matrix2) (F : E4 → Matrix2)
    (h : ℕ → E4 → Matrix2),
    Measure.QuasiMeasurePreserving φ.symm volume volume → IsOpen U →
    (∀ n, ContinuousOn (f n) (φ ⁻¹' U) ∧
      f n =ᵐ[(volume : Measure E4).restrict (φ ⁻¹' U)] h n) →
    (∀ C, IsCompact C → C ⊆ φ ⁻¹' U → TendstoUniformlyOn f F atTop C) →
    (∀ n, ContinuousOn (f n ∘ φ.symm) U ∧
      (f n ∘ φ.symm) =ᵐ[(volume : Measure E4).restrict U] (h n ∘ φ.symm)) ∧
    ∀ C, IsCompact C → C ⊆ U →
      TendstoUniformlyOn (fun n => f n ∘ φ.symm) (F ∘ φ.symm) atTop C

def ExpectedActualContinuousStageReadsKeepTheirSameCocycle : Prop :=
  ∀ (I : Type u) (O : I → Set E4) (h k : I → I → E4 → SU2),
    (∀ i, IsOpen (O i)) → ActualCocycle O h →
    (∀ i j, ContinuousOn (fun x => (k i j x : Matrix2)) (O i ∩ O j) ∧
      (fun x => (k i j x : Matrix2)) =ᵐ[(volume : Measure E4).restrict (O i ∩ O j)]
        (fun x => (h i j x : Matrix2))) →
    ActualCocycle O k

def ExpectedActualContinuousStageReadsKeepTheirSameDeckLaw : Prop :=
  ∀ (I : Type u) (Γ : Type v) (O : I → Set E4) (h k : I → I → E4 → SU2)
    (D : Γ → E4 → E4) (p : Γ → Equiv.Perm I) (w : Γ → I → E4 → SU2),
    (∀ i, IsOpen (O i)) → (∀ g, Continuous (D g) ∧
      Measure.QuasiMeasurePreserving (D g) volume volume) →
    (∀ g i, MapsTo (D g) (O i) (O (p g i))) →
    (∀ g i, Continuous (fun x => (w g i x : Matrix2))) →
    (∀ g i j x, x ∈ O i → x ∈ O j →
      h (p g i) (p g j) (D g x) = w g i x * h i j x * (w g j x)⁻¹) →
    (∀ i j, ContinuousOn (fun x => (k i j x : Matrix2)) (O i ∩ O j) ∧
      (fun x => (k i j x : Matrix2)) =ᵐ[(volume : Measure E4).restrict (O i ∩ O j)]
        (fun x => (h i j x : Matrix2))) →
    ∀ g i j x, x ∈ O i → x ∈ O j →
      k (p g i) (p g j) (D g x) = w g i x * k i j x * (w g j x)⁻¹

def ExpectedActualCompactChartReadsFeedTheirSameHomOverlapLimit : Prop :=
  ∀ (I : Type u) [Fintype I] (O : I → Set E4) (η : I → E4 → ℝ)
    (C : I → Set E4) (h : ℕ → I → I → E4 → SU2) (H : I → I → E4 → SU2),
    SupportedCutoffs O η → (∀ i, IsCompact (C i) ∧ C i ⊆ O i) →
    (∀ i j K, IsCompact K → K ⊆ O i ∩ O j →
      TendstoUniformlyOn (fun n x => (h n i j x : Matrix2)) (fun x => (H i j x : Matrix2)) atTop K) →
    ActualStageOverlapLimits O η C h H

def ExpectedOriginalExhaustedStagesSupplyTheirSameCommonHomInput : Prop :=
  ∀ (I : Type u) [Fintype I] (Γ : Type v) (O : I → Set E4) (φ : I → E4 ≃ₜ E4)
    (K : I × I → ℕ → Set E4)
    (g : ℕ → I → I → E4 → SU2) (G : I → I → E4 → SU2)
    (r : (I × I) → ℕ → Fin 4 → E4 → Matrix2)
    (L : (ij : I × I) → (m : ℕ) → OverlapWindowLimit (K ij m))
    (H : I × I → E4 → Matrix2) (J : I × I → Fin 4 → E4 → Matrix2)
    (D : Γ → E4 → E4) (p : Γ → Equiv.Perm I) (w : Γ → I → E4 → SU2),
    let W := fun ij : I × I => (φ ij.1) ⁻¹' (O ij.1 ∩ O ij.2)
    let h := fun (ij : I × I) n x => (g n ij.1 ij.2 (φ ij.1 x) : Matrix2)
    (∀ i, IsOpen (O i) ∧ Measure.QuasiMeasurePreserving (φ i).symm volume volume) →
    (∀ ij, IsActualOverlapCompactExhaustion (W ij) (K ij)) →
    ExhaustedOverlapRowsOf W K h r L H J →
    (∀ i j x, x ∈ O i → x ∈ O j → (G i j x : Matrix2) = H (i,j) ((φ i).symm x)) →
    (∀ n, ActualCocycle O (g n)) →
    (∀ a, Continuous (D a) ∧ Measure.QuasiMeasurePreserving (D a) volume volume) →
    (∀ a i, MapsTo (D a) (O i) (O (p a i))) →
    (∀ a i, Continuous (fun x => (w a i x : Matrix2))) →
    (∀ a n i j x, x ∈ O i → x ∈ O j →
      g n (p a i) (p a j) (D a x) = w a i x * g n i j x * (w a j x)⁻¹) →
    ∃ (g' : ℕ → I → I → E4 → SU2) (r' : ℕ → I → I → Fin 4 → E4 → Matrix2),
      (∀ n i j, ContinuousOn (fun x => (g' n i j x : Matrix2)) (O i ∩ O j) ∧
        (fun x => (g' n i j x : Matrix2)) =ᵐ[(volume : Measure E4).restrict (O i ∩ O j)]
          (fun x => (g n i j x : Matrix2)) ∧
        ∀ k, ContinuousOn (r' n i j k) (O i ∩ O j) ∧
          r' n i j k =ᵐ[(volume : Measure E4).restrict (O i ∩ O j)]
            (fun x => r (i,j) n k ((φ i).symm x))) ∧
      (∀ n, ActualCocycle O (g' n)) ∧
      (∀ a n i j x, x ∈ O i → x ∈ O j →
        g' n (p a i) (p a j) (D a x) = w a i x * g' n i j x * (w a j x)⁻¹) ∧
      (∀ n i j, ContinuousOn (fun x => (g n i j x : Matrix2)) (O i ∩ O j) →
        EqOn (g' n i j) (g n i j) (O i ∩ O j)) ∧
      (∀ i j C, IsCompact C → C ⊆ O i ∩ O j →
        TendstoUniformlyOn (fun n x => (g' n i j x : Matrix2)) (fun x => (G i j x : Matrix2)) atTop C ∧
        ∀ k, TendstoUniformlyOn (fun n => r' n i j k)
          (fun x => J (i,j) k ((φ i).symm x)) atTop C) ∧
      ∀ (η : I → E4 → ℝ) (C : I → Set E4), SupportedCutoffs O η →
        (∀ i, IsCompact (C i) ∧ C i ⊆ O i) → ActualStageOverlapLimits O η C g' G


open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values)

theorem the_actual_compact_sets_enter_their_same_exhaustion_interior :
    ExpectedActualCompactSetsEnterTheirSameExhaustionInterior := by
  intro W C K hK hC hCW
  have hMono : Monotone (fun m => interior (K m)) :=
    monotone_nat_of_le_succ fun m => interior_subset.trans ((hK.1 m).2.2)
  have hCover : C ⊆ ⋃ m, interior (K m) := fun x hx => mem_iUnion.mpr (hK.2 x (hCW hx))
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun m => interior (K m)) (fun _ => isOpen_interior) hCover
  refine ⟨s.sup id, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hm', hxm⟩ := mem_iUnion.mp hm
  exact hMono (Finset.le_sup (f := id) hm') hxm

private theorem on_ambient_mem {K : Set E4} (f : K →ᵇ Matrix2) {x : E4} (hx : x ∈ K) :
    onAmbient f x = f ⟨x, hx⟩ := by
  classical
  simp [onAmbient, hx]

private theorem on_ambient_continuous {K : Set E4} (f : K →ᵇ Matrix2) :
    ContinuousOn (onAmbient f) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun x => (on_ambient_mem f x.property).symm

private theorem restrict_rep {K C : Set E4} {h : E4 → Matrix2} {f : K →ᵇ Matrix2}
    (hC : MeasurableSet C) (hCK : C ⊆ K) (hf : MatrixRep K h f) :
    onAmbient f =ᵐ[(volume : Measure E4).restrict C] h := by
  have he := ae_mono (Measure.restrict_mono hCK le_rfl) hf
  filter_upwards [he, ae_restrict_mem (μ := volume) hC] with x he hx
  exact (on_ambient_mem f (hCK hx)).trans (he (hCK hx))

theorem the_actual_stage_representatives_agree_on_their_same_open_intersection :
    ExpectedActualStageRepresentativesAgreeOnTheirSameOpenIntersection := by
  intro W C K L h f g _hW hC _hCW hSub hf hg
  have hK : C ⊆ K := fun _ hx => interior_subset (hSub hx).1
  have hL : C ⊆ L := fun _ hx => interior_subset (hSub hx).2
  exact the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values C _ _ hC
    ((on_ambient_continuous f).mono hK) ((on_ambient_continuous g).mono hL)
    ((restrict_rep hC.measurableSet hK hf).trans (restrict_rep hC.measurableSet hL hg).symm)

private theorem glue_stage_rows {W : Set E4} {K : ℕ → Set E4} (hW : IsOpen W)
    (hK : IsActualOverlapCompactExhaustion W K) {h : E4 → Matrix2} (r : (m : ℕ) → K m →ᵇ Matrix2)
    (hr : ∀ m, MatrixRep (K m) h (r m)) :
    ∃ g : E4 → Matrix2, ContinuousOn g W ∧ g =ᵐ[(volume : Measure E4).restrict W] h ∧
      ∀ m, EqOn g (onAmbient (r m)) (interior (K m)) := by
  classical
  let g (x : E4) := if hx : x ∈ W then onAmbient (r (hK.2 x hx).choose) x else 0
  have hg (m : ℕ) : EqOn g (onAmbient (r m)) (interior (K m)) := by
    intro x hx
    have hxW : x ∈ W := (hK.1 m).2.1 (interior_subset hx)
    let j := (hK.2 x hxW).choose
    have hj : x ∈ interior (K j) := (hK.2 x hxW).choose_spec
    have hO : IsOpen (interior (K j) ∩ interior (K m)) := isOpen_interior.inter isOpen_interior
    have hEq := the_actual_stage_representatives_agree_on_their_same_open_intersection
      W _ (K j) (K m) h (r j) (r m) hW hO
      (fun _ hy => (hK.1 m).2.1 (interior_subset hy.2)) Subset.rfl (hr j) (hr m)
    have hRead : g x = onAmbient (r j) x := by simp only [g, dite_eq_left hxW, j]
    exact hRead.trans (hEq ⟨hj, hx⟩)
  have hLocalAE (m : ℕ) : g =ᵐ[(volume : Measure E4).restrict (interior (K m))] h := by
    have hRep := restrict_rep isOpen_interior.measurableSet interior_subset (hr m)
    filter_upwards [hRep, ae_restrict_mem (μ := volume) isOpen_interior.measurableSet] with x he hx
    exact (hg m hx).trans he
  refine ⟨g, ?_, ?_, hg⟩
  · apply hW.continuousOn_iff.mpr
    intro x hx
    obtain ⟨m, hm⟩ := hK.2 x hx
    have hLocal := ((on_ambient_continuous (r m)).mono interior_subset).congr (fun _ hy => hg m hy)
    exact isOpen_interior.continuousOn_iff.mp hLocal hm
  · have hEach : ∀ᵐ x ∂(volume : Measure E4), ∀ m, x ∈ interior (K m) → g x = h x :=
      ae_all_iff.mpr fun m => (ae_restrict_iff' isOpen_interior.measurableSet).mp (hLocalAE m)
    apply (ae_restrict_iff' hW.measurableSet).mpr
    filter_upwards [hEach] with x he hx
    obtain ⟨m, hm⟩ := hK.2 x hx
    exact he m hm

private theorem ambient_uniform_read {K C : Set E4} (hCK : C ⊆ K)
    {f : ℕ → K →ᵇ Matrix2} {F : K →ᵇ Matrix2} (h : Tendsto f atTop (𝓝 F)) :
    TendstoUniformlyOn (fun n => onAmbient (f n)) (onAmbient F) atTop C := by
  have hU := Metric.tendstoUniformly_iff.mp (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hU ε hε] with n he x hx
  simpa only [on_ambient_mem _ (hCK hx)] using he (⟨x, hCK hx⟩ : K)

private theorem uniform_reads_on_compacts {W : Set E4} {K : ℕ → Set E4}
    (hK : IsActualOverlapCompactExhaustion W K) (f : (m : ℕ) → ℕ → K m →ᵇ Matrix2)
    (F : (m : ℕ) → K m →ᵇ Matrix2) {g : ℕ → E4 → Matrix2} {G : E4 → Matrix2}
    (hg : ∀ n m, EqOn (g n) (onAmbient (f m n)) (interior (K m)))
    (hG : ∀ m, EqOn (onAmbient (F m)) G (interior (K m)))
    (hu : ∀ m, Tendsto (f m) atTop (𝓝 (F m))) :
    ∀ C, IsCompact C → C ⊆ W → TendstoUniformlyOn g G atTop C := by
  intro C hC hCW
  obtain ⟨m, hm⟩ := the_actual_compact_sets_enter_their_same_exhaustion_interior W C K hK hC hCW
  have h := ambient_uniform_read (hm.trans interior_subset) (hu m)
  exact (h.congr (Eventually.of_forall fun n _ hx => (hg n m (hm hx)).symm)).congr_right
    (fun _ hx => hG m (hm hx))

theorem the_actual_exhausted_stage_rows_give_their_same_continuous_reads :
    ExpectedActualExhaustedStageRowsGiveTheirSameContinuousReads := by
  classical
  intro W K h D L H DL hW hK hL hH hDL
  let read (n : ℕ) := glue_stage_rows hW hK (fun m => (L m).rep n) (fun m => (hL m).1 n)
  let readD (n : ℕ) (i : Fin 4) :=
    glue_stage_rows hW hK (fun m => (L m).firstRep n i) (fun m => (hL m).2.1 n i)
  let g (n : ℕ) := (read n).choose
  let dg (n : ℕ) (i : Fin 4) := (readD n i).choose
  have hg (n : ℕ) := (read n).choose_spec
  have hd (n : ℕ) (i : Fin 4) := (readD n i).choose_spec
  refine ⟨g, dg, fun n => ⟨(hg n).1, fun i => (hd n i).1, (hg n).2.1, fun i => (hd n i).2.1⟩,
    fun n m => ⟨(hg n).2.2 m, fun i => (hd n i).2.2 m⟩, ?_, ?_⟩
  · intro C hC hCW
    exact ⟨uniform_reads_on_compacts hK (fun m => (L m).rep) (fun m => (L m).value)
      (fun n => (hg n).2.2) hH (fun m => (hL m).2.2.1) C hC hCW,
      fun i => uniform_reads_on_compacts hK (fun m n => (L m).firstRep n i) (fun m => (L m).firstValue i)
        (fun n => (hd n i).2.2) (fun m => hDL m i) (fun m => (hL m).2.2.2.1 i) C hC hCW⟩
  · intro n hn
    exact the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values W _ _ hW (hg n).1 hn
      (hg n).2.1



private theorem su2_closed : IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
  have hd : Continuous (Matrix.det : Matrix2 → ℂ) := by
    rw [show (Matrix.det : Matrix2 → ℂ) =
      (fun A : Matrix2 => A 0 0 * A 1 1 - A 0 1 * A 1 0) from funext Matrix.det_fin_two]
    fun_prop
  rw [show (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) =
    (unitary Matrix2 : Set Matrix2) ∩ Matrix.det ⁻¹' ({1} : Set ℂ) from by
      ext A
      exact Matrix.mem_specialUnitaryGroup_iff]
  exact isClosed_unitary.inter (isClosed_singleton.preimage hd)

private theorem continuous_mem_closed_on_open {W : Set E4} (hW : IsOpen W)
    {g : E4 → Matrix2} (hg : ContinuousOn g W) {S : Set Matrix2} (hS : IsClosed S)
    (hMem : ∀ᵐ x ∂(volume : Measure E4).restrict W, g x ∈ S) :
    ∀ x ∈ W, g x ∈ S := by
  let bad := W ∩ g ⁻¹' Sᶜ
  have hBad : IsOpen bad := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (hW.mem_nhds hx.1) ?_
    exact hg.continuousAt (hW.mem_nhds hx.1) (hS.isOpen_compl.mem_nhds hx.2)
  have hNull : (volume : Measure E4) bad = 0 := by
    have h := ae_imp_of_ae_restrict hMem
    simp only [ae_iff, Classical.not_imp] at h
    exact h
  intro x hx
  by_contra hn
  have hxb : x ∈ bad := ⟨hx, hn⟩
  simp [hBad.eq_empty_of_measure_zero hNull] at hxb

theorem the_actual_continuous_stage_read_keeps_its_original_su2_values :
    ExpectedActualContinuousStageReadKeepsItsOriginalSU2Values := by
  classical
  intro W h g hW hg hAe
  have hMem : ∀ᵐ x ∂(volume : Measure E4).restrict W,
      g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    filter_upwards [hAe] with x hx
    rw [hx]
    exact (h x).property
  have hp := continuous_mem_closed_on_open hW hg su2_closed hMem
  let k (x : E4) : SU2 := if hx : x ∈ W then ⟨g x, hp x hx⟩ else 1
  have hRead (x : E4) (hx : x ∈ W) : (k x : Matrix2) = g x := by
    simp only [k, dite_eq_left hx]
  have hk : ContinuousOn (fun x => (k x : Matrix2)) W := hg.congr hRead
  have hae : (fun x => (k x : Matrix2)) =ᵐ[(volume : Measure E4).restrict W]
      (fun x => (h x : Matrix2)) := by
    filter_upwards [hAe, ae_restrict_mem (μ := volume) hW.measurableSet] with x he hx
    exact (hRead x hx).trans he
  refine ⟨k, hRead, hk, hae, fun hh x hx => ?_⟩
  exact Subtype.ext
    (the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values W _ _ hW hk hh hae hx)

private theorem ae_comp_on_open {S T : Set E4} {d : E4 → E4}
    (hS : IsOpen S) (hT : IsOpen T) (hd : Measure.QuasiMeasurePreserving d volume volume)
    (hST : MapsTo d S T) {f g : E4 → Matrix2}
    (h : f =ᵐ[(volume : Measure E4).restrict T] g) :
    (f ∘ d) =ᵐ[(volume : Measure E4).restrict S] (g ∘ d) := by
  have he : ∀ᵐ y ∂(volume : Measure E4), y ∈ T → f y = g y :=
    (ae_restrict_iff' hT.measurableSet).mp h
  have hPull : ∀ᵐ x ∂(volume : Measure E4), d x ∈ T → f (d x) = g (d x) :=
    hd.ae (p := fun y => y ∈ T → f y = g y) he
  apply (ae_restrict_iff' hS.measurableSet).mpr
  exact hPull.mono fun x hx hxs => hx (hST hxs)

theorem the_actual_local_stage_reads_return_to_their_same_physical_window :
    ExpectedActualLocalStageReadsReturnToTheirSamePhysicalWindow := by
  intro U φ f F h hφ hU hf hu
  have hPre : IsOpen (φ ⁻¹' U) := hU.preimage φ.continuous
  have hMaps : MapsTo φ.symm U (φ ⁻¹' U) := by
    intro x hx
    change φ (φ.symm x) ∈ U
    rw [φ.apply_symm_apply]
    exact hx
  refine ⟨fun n => ⟨(hf n).1.comp φ.symm.continuous.continuousOn hMaps,
    ae_comp_on_open hU hPre hφ hMaps (hf n).2⟩, ?_⟩
  intro C hC hCU
  have hImg : φ.symm '' C ⊆ φ ⁻¹' U := image_subset_iff.mpr (hMaps.mono_left hCU)
  exact ((hu _ (hC.image φ.symm.continuous) hImg).comp φ.symm).mono
    (fun x hx => mem_image_of_mem φ.symm hx)

theorem the_actual_continuous_stage_reads_keep_their_same_cocycle :
    ExpectedActualContinuousStageReadsKeepTheirSameCocycle.{u} := by
  intro I O h k hO hCoc hr
  constructor
  · intro i x hx
    have hc : ContinuousOn (fun y => (k i i y : Matrix2)) (O i) := by simpa only [inter_self] using (hr i i).1
    have he : (fun y => (k i i y : Matrix2)) =ᵐ[(volume : Measure E4).restrict (O i)]
        (fun _ => (1 : Matrix2)) := by
      have hAe : (fun y => (k i i y : Matrix2)) =ᵐ[(volume : Measure E4).restrict (O i)]
          (fun y => (h i i y : Matrix2)) := by simpa only [inter_self] using (hr i i).2
      filter_upwards [hAe, ae_restrict_mem (μ := volume) (hO i).measurableSet] with y hy hyO
      exact hy.trans (congrArg (fun z : SU2 => (z : Matrix2)) (hCoc.1 i y hyO))
    exact Subtype.ext
      (the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values (O i)
        _ _ (hO i) hc continuousOn_const he hx)
  · intro i j l x hi hj hl
    let S := O i ∩ O j ∩ O l
    have hS : IsOpen S := ((hO i).inter (hO j)).inter (hO l)
    have hij : S ⊆ O i ∩ O j := inter_subset_left
    have hjl : S ⊆ O j ∩ O l := fun _ hx => ⟨hx.1.2, hx.2⟩
    have hil : S ⊆ O i ∩ O l := fun _ hx => ⟨hx.1.1, hx.2⟩
    have hL : ContinuousOn (fun y => (k i j y : Matrix2) * (k j l y : Matrix2)) S :=
      ((hr i j).1.mono hij).mul ((hr j l).1.mono hjl)
    have hR : ContinuousOn (fun y => (k i l y : Matrix2)) S := (hr i l).1.mono hil
    have he : (fun y => (k i j y : Matrix2) * (k j l y : Matrix2)) =ᵐ[(volume : Measure E4).restrict S]
        (fun y => (k i l y : Matrix2)) := by
      have e₁ := ae_mono (Measure.restrict_mono hij le_rfl) (hr i j).2
      have e₂ := ae_mono (Measure.restrict_mono hjl le_rfl) (hr j l).2
      have e₃ := ae_mono (Measure.restrict_mono hil le_rfl) (hr i l).2
      filter_upwards [e₁, e₂, e₃, ae_restrict_mem (μ := volume) hS.measurableSet] with y h₁ h₂ h₃ hy
      change (k i j y : Matrix2) = (h i j y : Matrix2) at h₁
      change (k j l y : Matrix2) = (h j l y : Matrix2) at h₂
      change (k i l y : Matrix2) = (h i l y : Matrix2) at h₃
      rw [h₁, h₂, h₃]
      exact congrArg (fun z : SU2 => (z : Matrix2)) (hCoc.2 i j l y hy.1.1 hy.1.2 hy.2)
    exact Subtype.ext
      (the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values S
        _ _ hS hL hR he ⟨⟨hi, hj⟩, hl⟩)

private theorem continuous_su2_inverse_read {w : E4 → SU2}
    (hw : Continuous (fun x => (w x : Matrix2))) :
    Continuous (fun x => (↑((w x)⁻¹ : SU2) : Matrix2)) := by
  change Continuous (fun x => (w x : Matrix2)ᴴ)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact ((continuous_apply i).comp ((continuous_apply j).comp hw)).star

theorem the_actual_continuous_stage_reads_keep_their_same_deck_law :
    ExpectedActualContinuousStageReadsKeepTheirSameDeckLaw.{u,v} := by
  intro I Γ O h k D p w hO hD hMaps hw hDeck hr a i j x hi hj
  let S := O i ∩ O j
  let T := O (p a i) ∩ O (p a j)
  have hS : IsOpen S := (hO i).inter (hO j)
  have hT : IsOpen T := (hO (p a i)).inter (hO (p a j))
  have hST : MapsTo (D a) S T := fun _ hx => ⟨hMaps a i hx.1, hMaps a j hx.2⟩
  let kL := fun y => (k (p a i) (p a j) (D a y) : Matrix2)
  let kR := fun y => (w a i y : Matrix2) * (k i j y : Matrix2) * (↑((w a j y)⁻¹ : SU2) : Matrix2)
  have hcL : ContinuousOn kL S := (hr (p a i) (p a j)).1.comp (hD a).1.continuousOn hST
  have hcR : ContinuousOn kR S :=
    ((hw a i).continuousOn.mul (hr i j).1).mul (continuous_su2_inverse_read (hw a j)).continuousOn
  have hAeL := ae_comp_on_open hS hT (hD a).2 hST (hr (p a i) (p a j)).2
  have hAe : kL =ᵐ[(volume : Measure E4).restrict S] kR := by
    filter_upwards [hAeL, (hr i j).2, ae_restrict_mem (μ := volume) hS.measurableSet] with y hy₁ hy₂ hy
    change (k (p a i) (p a j) (D a y) : Matrix2) =
      (w a i y : Matrix2) * (k i j y : Matrix2) * (↑((w a j y)⁻¹ : SU2) : Matrix2)
    change (k (p a i) (p a j) (D a y) : Matrix2) = (h (p a i) (p a j) (D a y) : Matrix2) at hy₁
    change (k i j y : Matrix2) = (h i j y : Matrix2) at hy₂
    rw [hy₁, hy₂]
    exact congrArg (fun z : SU2 => (z : Matrix2)) (hDeck a i j y hy.1 hy.2)
  exact Subtype.ext
    (the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values S _ _ hS hcL hcR hAe ⟨hi, hj⟩)

open OriginalStageCocyclesReachTheirActualCommonPolarBundle
  (the_actual_stage_chart_windows_have_their_same_compact_supported_overlaps)

theorem the_actual_compact_chart_reads_feed_their_same_hom_overlap_limit :
    ExpectedActualCompactChartReadsFeedTheirSameHomOverlapLimit.{u} := by
  intro I _ O η C h H hSupport hC hu i j
  have hWin := the_actual_stage_chart_windows_have_their_same_compact_supported_overlaps
    I O η C hSupport hC i j
  rw [hWin.1]
  exact hu j i _ hWin.2.1 hWin.2.2



theorem the_original_exhausted_stages_supply_their_same_common_hom_input :
    ExpectedOriginalExhaustedStagesSupplyTheirSameCommonHomInput.{u,v} := by
  classical
  intro I _ Γ O φ K g G r L H J D p w W h hO hK hRows hG hCoc hD hMaps hw hDeck
  have hOpen (i j : I) : IsOpen (O i ∩ O j) := (hO i).1.inter (hO j).1
  have hOpenW (ij : I × I) : IsOpen (W ij) :=
    (hOpen ij.1 ij.2).preimage (φ ij.1).continuous
  have hReads (ij : I × I) := the_actual_exhausted_stage_rows_give_their_same_continuous_reads
    (W ij) (K ij) (h ij) (r ij) (L ij) (H ij) (J ij) (hOpenW ij) (hK ij)
    (hRows.1 ij) (hRows.2.2.2.1 ij) (hRows.2.2.2.2 ij)
  let f (ij : I × I) := (hReads ij).choose
  have hReadF (ij : I × I) := (hReads ij).choose_spec
  let df (ij : I × I) := (hReadF ij).choose
  have hRead (ij : I × I) := (hReadF ij).choose_spec
  have hPhysicalValue (i j : I) := the_actual_local_stage_reads_return_to_their_same_physical_window
    (O i ∩ O j) (φ i) (f (i,j)) (H (i,j)) (h (i,j)) (hO i).2 (hOpen i j)
    (fun n => ⟨((hRead (i,j)).1 n).1, ((hRead (i,j)).1 n).2.2.1⟩)
    (fun C hC hCW => ((hRead (i,j)).2.2.1 C hC hCW).1)
  have hPhysicalRow (i j : I) (l : Fin 4) := the_actual_local_stage_reads_return_to_their_same_physical_window
    (O i ∩ O j) (φ i) (fun n => df (i,j) n l) (J (i,j) l) (fun n => r (i,j) n l)
    (hO i).2 (hOpen i j)
    (fun n => ⟨((hRead (i,j)).1 n).2.1 l, ((hRead (i,j)).1 n).2.2.2 l⟩)
    (fun C hC hCW => ((hRead (i,j)).2.2.1 C hC hCW).2 l)
  have hValueAE (n : ℕ) (i j : I) :
      (f (i,j) n ∘ (φ i).symm) =ᵐ[(volume : Measure E4).restrict (O i ∩ O j)]
        (fun x => (g n i j x : Matrix2)) := by
    have he : h (i,j) n ∘ (φ i).symm = (fun x => (g n i j x : Matrix2)) := by
      funext x
      change (g n i j (φ i ((φ i).symm x)) : Matrix2) = _
      rw [(φ i).apply_symm_apply]
    exact (((hPhysicalValue i j).1 n).2).trans (Eventually.of_forall (congrFun he))
  have hSU (n : ℕ) (i j : I) := the_actual_continuous_stage_read_keeps_its_original_su2_values
    (O i ∩ O j) (g n i j) (f (i,j) n ∘ (φ i).symm) (hOpen i j)
    ((hPhysicalValue i j).1 n).1 (hValueAE n i j)
  let g' (n : ℕ) (i j : I) := (hSU n i j).choose
  let r' (n : ℕ) (i j : I) (l : Fin 4) := df (i,j) n l ∘ (φ i).symm
  have hg' (n : ℕ) (i j : I) := (hSU n i j).choose_spec
  have hReadOut (n : ℕ) (i j : I) :
      ContinuousOn (fun x => (g' n i j x : Matrix2)) (O i ∩ O j) ∧
      (fun x => (g' n i j x : Matrix2)) =ᵐ[(volume : Measure E4).restrict (O i ∩ O j)]
        (fun x => (g n i j x : Matrix2)) :=
    ⟨(hg' n i j).2.1, (hg' n i j).2.2.1⟩
  have hu (i j : I) (C : Set E4) (hC : IsCompact C) (hSub : C ⊆ O i ∩ O j) :
      TendstoUniformlyOn (fun n x => (g' n i j x : Matrix2)) (fun x => (G i j x : Matrix2)) atTop C := by
    have h := (hPhysicalValue i j).2 C hC hSub
    exact (h.congr (Eventually.of_forall fun n x hx => ((hg' n i j).1 x (hSub hx)).symm)).congr_right
      (fun x hx => (hG i j x (hSub hx).1 (hSub hx).2).symm)
  refine ⟨g', r', ?_, ?_, ?_, fun n i j => (hg' n i j).2.2.2, ?_, ?_⟩
  · intro n i j
    exact ⟨(hReadOut n i j).1, (hReadOut n i j).2, fun l => (hPhysicalRow i j l).1 n⟩
  · intro n
    exact the_actual_continuous_stage_reads_keep_their_same_cocycle I O (g n) (g' n)
      (fun i => (hO i).1) (hCoc n) (hReadOut n)
  · intro a n
    exact the_actual_continuous_stage_reads_keep_their_same_deck_law I Γ O (g n) (g' n) D p w
      (fun i => (hO i).1) hD hMaps hw (fun a => hDeck a n) (hReadOut n) a
  · intro i j C hC hSub
    exact ⟨hu i j C hC hSub, fun l => (hPhysicalRow i j l).2 C hC hSub⟩
  · intro η C hη hC
    exact the_actual_compact_chart_reads_feed_their_same_hom_overlap_limit I O η C g' G hη hC hu

end KnotHolonomy.ProofExecution20261113.OriginalExhaustedStagesSupplyTheirActualCommonHomInput

