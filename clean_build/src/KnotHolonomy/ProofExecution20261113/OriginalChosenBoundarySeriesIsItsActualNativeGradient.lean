import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyChoiceSuppliesItsActualSpatialSeries
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryFiniteGradientLimitsAreTheirActualGradient
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity

noncomputable section
open Set Filter Function Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyChoiceSuppliesItsActualSpatialSeries
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryFiniteGradientLimitsAreTheirActualGradient
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- Prefix in the original ℓ¹ perturbation coordinates; the original family is untouched. -/
def originalCoefficientPrefix (pi : Perturbation) (m : ℕ) : Perturbation :=
  ∑ i ∈ Finset.range m, (lp.single 1 i (pi i) : Perturbation)

def ExpectedWholeB2787 : Prop :=
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
  ∀ (P : WeightedFamily K) (V : SmoothGradientOutput ν P)
    (tame : ℕ → ℕ → ℝ),
    (∀ k i, 0 ≤ tame k i) →
    (∀ i, IntrinsicGeneratorBasicGoal (P.generator i)) →
    (∀ A : SmoothConnection K, ∃ k : ℕ,
      ∀ i, |intrinsicValue (P.generator i) A| ≤ tame k i) →
    (∀ (m : ℕ) (A : SmoothConnection K) (B : Fin m → SmoothConnection K) (j : ℕ), ∃ k : ℕ,
      ∀ (i : ℕ) (x : Fin m → ℝ),
        ‖iteratedFDeriv ℝ j (fun y : Fin m → ℝ =>
          intrinsicValue (P.generator i) (affineConnection A B y)) x‖ ≤ tame k i) →
    ∀ (O : ℕ → Set E₃) (ψ : ℕ → E₃ → Complement K)
      (A : ℕ → SmoothConnection K) (D : ℕ → ℕ → Set E₃),
      (∀ c, IsOpen (O c)) →
      (∀ c, ContMDiffOn 𝓘(ℝ, E₃) (𝓡 3) ∞ (ψ c) (O c)) →
      (∀ c n, IsCompact (D c n) ∧ D c n ⊆ O c) →
      (∀ (c : ℕ) (C : Set E₃), IsCompact C → C ⊆ O c → ∃ n : ℕ, C ⊆ D c n) →
      ∀ (U : ℕ → Set (Complement K)) (coord : ℕ → Complement K → E₃),
      (∀ c, IsOpen (U c)) →
      (∀ c, ContMDiffOn (𝓡 3) 𝓘(ℝ, E₃) ∞ (coord c) (U c)) →
      (∀ c, MapsTo (ψ c) (O c) (U c)) →
      (∀ c, MapsTo (coord c) (U c) (O c)) →
      (∀ c, LeftInvOn (coord c) (ψ c) (O c)) →
      (∀ c, RightInvOn (coord c) (ψ c) (U c)) →
      ∃ (Q : WeightedFamily K) (M : ℕ → ℕ → ℕ → ℕ → ℝ)
        (T : Perturbation →L[ℝ] Perturbation) (VQ : SmoothGradientOutput ν Q),
        Q.generator = P.generator ∧
        SeriesAnalyticGoal Q ∧
        (∀ i, P.weight i ≤ Q.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ pi i, T pi i = pi i * (P.weight i / Q.weight i)) ∧
        (∀ pi A₀, VQ.gradient pi A₀ = V.gradient (T pi) A₀) ∧
        (∀ i A₀, VQ.gradient (lp.single 1 i (Q.weight i)) A₀ =
          V.gradient (lp.single 1 i (P.weight i)) A₀) ∧
        (∀ c n j i, 0 ≤ M c n j i) ∧
        (∀ c n j i : ℕ, Encodable.encode (c,n,j) ≤ i →
          M c n j i / Q.weight i ≤ (1 / 2 : ℝ) ^ i) ∧
        ∀ (c : ℕ) (s : Fin 3) (pi : Perturbation),
          let eval := fun (G : SmoothConnection K) (x : E₃) =>
            G.val (ψ c x) (patchedConeFrame K (ν : ℝ) 1 (ψ c x) s)
          let a := fun i : ℕ =>
            eval (VQ.gradient (lp.single 1 i (Q.weight i)) (A c))
          let row := fun x : E₃ => ∑' i : ℕ, coefficient Q pi i • a i x
          let actual := eval (VQ.gradient pi (A c))
          let finite := fun m => eval (VQ.gradient (originalCoefficientPrefix pi m) (A c))
          EqOn row actual (O c) ∧
          ContDiffOn ℝ ∞ actual (O c) ∧
          (∀ (j : ℕ) x, x ∈ O c →
            iteratedFDerivWithin ℝ j actual (O c) x =
              ∑' i : ℕ, coefficient Q pi i • iteratedFDerivWithin ℝ j (a i) (O c) x) ∧
          TendstoLocallyUniformlyOn finite actual atTop (O c) ∧
          (∀ j : ℕ, TendstoLocallyUniformlyOn
            (fun m => iteratedFDerivWithin ℝ j (finite m) (O c))
            (iteratedFDerivWithin ℝ j actual (O c)) atTop (O c)) ∧
          (∀ (n j m : ℕ) x, x ∈ D c n →
            ‖iteratedFDerivWithin ℝ j (finite m) (O c) x -
              iteratedFDerivWithin ℝ j actual (O c) x‖ ≤
              ∑' i : ℕ, |coefficient Q pi (i + m)| * M c n j (i + m)) ∧
          (∀ (n j m : ℕ), Encodable.encode (c,n,j) ≤ m →
            ∀ x, x ∈ D c n →
              ‖iteratedFDerivWithin ℝ j (finite m) (O c) x -
                iteratedFDerivWithin ℝ j actual (O c) x‖ ≤ (1 / 2 : ℝ) ^ m * ‖pi‖)

theorem originalCoefficientPrefix_apply (pi : Perturbation) (m i : ℕ) :
    originalCoefficientPrefix pi m i = if i < m then pi i else 0 := by
  classical
  unfold originalCoefficientPrefix
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hi : i < m
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · exact lp.single_apply_self (E := fun _ : ℕ => ℝ) 1 i (pi i)
    · intro j _ hji
      exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 j (pi j) (Ne.symm hji)
    · exact fun h => (h (Finset.mem_range.mpr hi)).elim
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j hj
    apply lp.single_apply_ne
    intro hij
    exact hi (hij.symm ▸ Finset.mem_range.mp hj)

open Bundle
attribute [local instance] LieRing.ofAssociativeRing

private theorem actual_su2_is_closed_B2787 : IsClosed (su2 : Set Matrix2) := by
  have hC : Continuous (fun A : Matrix2 => Aᴴ) := continuous_id.matrix_conjTranspose
  have hT : Continuous (fun A : Matrix2 => Matrix.trace A) := by
    unfold Matrix.trace
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).comp (continuous_apply i)
  change IsClosed {A : Matrix2 | Aᴴ = -A ∧ Matrix.trace A = 0}
  exact (isClosed_eq hC continuous_neg).inter (isClosed_eq hT continuous_const)

private theorem locally_uniform_native_limit_congr_on_chart
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set E₃} (hO : IsOpen O) {f : ℕ → E₃ → X} {g h : E₃ → X}
    (hL : TendstoLocallyUniformlyOn f g atTop O) (he : EqOn g h O) :
    TendstoLocallyUniformlyOn f h atTop O := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).mpr ?_
  intro C hC hCompact
  have k := (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).mp hL C hC hCompact
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp k ε hε] with m hm x hx
  rw [← he (hC hx)]
  exact hm x hx

private theorem original_local_native_series_reads_the_actual_gradient
    {K : Representative} {ν : ℕ} (hν : (ν : ℝ) ≠ 0)
    (Q : WeightedFamily K) (hQ : SeriesAnalyticGoal Q)
    (VQ : SmoothGradientOutput ν Q) (A : SmoothConnection K) (pi : Perturbation)
    (O : Set E₃) (U : Set (Complement K))
    (ψ : E₃ → Complement K) (coord : Complement K → E₃)
    (hO : IsOpen O) (hU : IsOpen U)
    (hCoord : ContMDiffOn (𝓡 3) 𝓘(ℝ, E₃) ∞ coord U)
    (hψU : MapsTo ψ O U) (hCoordO : MapsTo coord U O)
    (hLeft : LeftInvOn coord ψ O) (hRight : RightInvOn coord ψ U)
    (R : Fin 3 → E₃ → Matrix2)
    (hR : ∀ i, ContDiffOn ℝ ∞ (R i) O)
    (hLU : ∀ i, TendstoLocallyUniformlyOn
      (fun m x => (VQ.gradient (originalCoefficientPrefix pi m) A).val (ψ x)
        (patchedConeFrame K (ν : ℝ) 1 (ψ x) i)) (R i) atTop O) :
    ∀ i, EqOn (R i) (fun x => (VQ.gradient pi A).val (ψ x)
      (patchedConeFrame K (ν : ℝ) 1 (ψ x) i)) O := by
  classical
  have hRsu (i : Fin 3) (x : E₃) (hx : x ∈ O) : R i x ∈ su2 :=
    actual_su2_is_closed_B2787.mem_of_tendsto ((hLU i).tendsto_at hx)
      (Filter.Eventually.of_forall (fun m => (VQ.gradient (originalCoefficientPrefix pi m) A).2.1 _ _))
  intro i x hx
  let p₀ := ψ x
  have hp₀ : p₀ ∈ U := hψU hx
  obtain ⟨χ, _, hχSupp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) p₀).mem_iff.mp (hU.mem_nhds hp₀)
  let W : Set (Complement K) := U ∩ interior {p | χ p = 1}
  have hWOpen : IsOpen W := hU.inter isOpen_interior
  have hp₀W : p₀ ∈ W := by
    refine ⟨hp₀, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact χ.eventuallyEq_one
  let g (j : Fin 3) (p : Complement K) : Matrix2 := χ p • R j (coord p)
  have hGsu (j : Fin 3) (p : Complement K) : g j p ∈ su2 := by
    by_cases hp : p ∈ U
    · exact su2.smul_mem (χ p) (hRsu j (coord p) (hCoordO hp))
    · have hχ0 : χ p = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hp' => hp (hχSupp hp'))
      simp [g,hχ0]
  have hGcoeffSmooth (j : Fin 3) :
      ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (g j) := by
    have hSupp : tsupport (g j) ⊆ tsupport (χ : Complement K → ℝ) := by
      apply closure_minimal
      · intro p hp
        by_contra hn
        exact hp (by simp only [g,image_eq_zero_of_notMem_tsupport hn,zero_smul])
      · exact isClosed_tsupport _
    apply contMDiff_of_tsupport
    intro p hp
    have hpU : p ∈ U := hχSupp (hSupp hp)
    have hRdiff : ContMDiffOn 𝓘(ℝ, E₃) 𝓘(ℝ, Matrix2) ∞ (R j) O :=
      (hR j).contMDiffOn
    exact χ.contMDiff.contMDiffAt.smul
      (((hRdiff.comp hCoord hCoordO) p hpU).contMDiffAt (hU.mem_nhds hpU))
  let L (p : Complement K) : TangentSpace (𝓡 3) p →L[ℝ] Matrix2 :=
    ∑ j : Fin 3, (patchedConeCoframe K (ν : ℝ) 1 p j).smulRight (g j p)
  have hLSu (p : Complement K) (v : TangentSpace (𝓡 3) p) : L p v ∈ su2 := by
    simp only [L,sum_apply,ContinuousLinearMap.smulRight_apply]
    exact sum_mem (fun j _ => su2.smul_mem _ (hGsu j p))
  have hLSmooth : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun v : TangentBundle (𝓡 3) (Complement K) => L v.proj v.2) := by
    have hForm :
        (fun v : TangentBundle (𝓡 3) (Complement K) => L v.proj v.2) =
        fun v => ∑ j : Fin 3,
          (patchedConeCoframe K (ν : ℝ) 1 v.proj j v.2) • g j v.proj := by
      funext v
      simp only [L,sum_apply,ContinuousLinearMap.smulRight_apply]
    rw [hForm]
    exact contMDiff_finsetSum (fun j _ =>
      (patchedConeCoframe_contMDiff K hν 1 j).smul
        ((hGcoeffSmooth j).comp (contMDiff_proj _)))
  let G : SmoothConnection K := ⟨L,hLSu,hLSmooth⟩
  have hGFrame (j : Fin 3) (p : Complement K) (hp : p ∈ W) :
      G.val p (patchedConeFrame K (ν : ℝ) 1 p j) = R j (coord p) := by
    have hχ1 : χ p = 1 := interior_subset (s := {q : Complement K | χ q = 1}) hp.2
    change L p (patchedConeFrame K (ν : ℝ) 1 p j) = _
    simp only [L,sum_apply,ContinuousLinearMap.smulRight_apply,
      patchedConeCoframe_frame K hν 1,ite_smul,one_smul,zero_smul]
    simp [g,hχ1]
  have hUniform (C : Set (Complement K)) (hC : IsCompact C) (hCW : C ⊆ W) (j : Fin 3) :
      TendstoUniformlyOn
        (fun m p => (VQ.gradient (originalCoefficientPrefix pi m) A).val p
          (patchedConeFrame K (ν : ℝ) 1 p j))
        (fun p => G.val p (patchedConeFrame K (ν : ℝ) 1 p j)) atTop C := by
    have hCU : C ⊆ U := fun p hp => (hCW hp).1
    have hImageC : IsCompact (coord '' C) :=
      hC.image_of_continuousOn (hCoord.continuousOn.mono hCU)
    have hImageO : coord '' C ⊆ O := by
      rintro _ ⟨p,hp,rfl⟩
      exact hCoordO (hCU hp)
    have hOn := (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).mp
      (hLU j) (coord '' C) hImageO hImageC
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hOn ε hε] with m hm p hp
    have h := hm (coord p) ⟨p,hp,rfl⟩
    rw [hRight (hCU hp)] at h
    rw [hGFrame j p (hCW hp)]
    exact h
  have hActual :=
    (the_same_boundary_finite_gradient_limits_are_their_actual_gradient K ν hν Q hQ
      VQ A pi (originalCoefficientPrefix pi) (fun m j => originalCoefficientPrefix_apply pi m j)
      W hWOpen G hUniform).2
  have hv := hActual p₀ hp₀W (patchedConeFrame K (ν : ℝ) 1 p₀ i)
  rw [hGFrame i p₀ hp₀W,show coord p₀ = x from hLeft hx] at hv
  exact hv

theorem the_same_chosen_boundary_chart_series_is_its_actual_native_gradient : ExpectedWholeB2787 := by
  classical
  intro K ν hν P V tame hTame hBasic hValue hAffine O ψ A D hO hψ hD hCover
    U coord hU hCoord hψU hCoordO hLeft hRight
  obtain ⟨Q,M,hGen,hAnalytic,hWeight,_hTameDecay,_hTameSum,_hTameTail,_hSingleton,
    _hDense,hNonneg,_hOldBound,hSpatialDecay,_hSpatialSum,_hSpatialTail,_hCompact,
    T,VQ,hT,hCoordT,hGradient,hAtomGradient,_hSameAtom,_hNewBound,hSeries⟩ :=
    the_same_boundary_holonomy_choice_supplies_its_actual_spatial_series
      K ν hν P V tame hTame hBasic hValue hAffine O ψ A D hO hψ hD hCover
  refine ⟨Q,M,T,VQ,hGen,hAnalytic,hWeight,hT,hCoordT,hGradient,hAtomGradient,
    hNonneg,hSpatialDecay,?_⟩
  intro c s pi eval a row actual finite
  let atomThree (i : Fin 3) (j : ℕ) (x : E₃) :=
    (VQ.gradient (lp.single 1 j (Q.weight j)) (A c)).val (ψ c x)
      (patchedConeFrame K (ν : ℝ) 1 (ψ c x) i)
  let rows (i : Fin 3) (x : E₃) := ∑' j : ℕ, coefficient Q pi j • atomThree i j x
  let finiteThree (i : Fin 3) (m : ℕ) (x : E₃) :=
    (VQ.gradient (originalCoefficientPrefix pi m) (A c)).val (ψ c x)
      (patchedConeFrame K (ν : ℝ) 1 (ψ c x) i)
  have hEach (i : Fin 3) :=
    hSeries c i pi (originalCoefficientPrefix pi) (originalCoefficientPrefix_apply pi)
  have hRowsSm (i : Fin 3) : ContDiffOn ℝ ∞ (rows i) (O c) := by
    obtain ⟨_,_,_,_,hSmooth,_,_⟩ := hEach i
    exact hSmooth
  have hRowsLU (i : Fin 3) : TendstoLocallyUniformlyOn
      (finiteThree i) (rows i) atTop (O c) := by
    obtain ⟨_,_,_,_,_,_,hLocal,_⟩ := hEach i
    exact hLocal
  have hEq : EqOn row actual (O c) :=
    original_local_native_series_reads_the_actual_gradient (ne_of_gt hν) Q hAnalytic
      VQ (A c) pi (O c) (U c) (ψ c) (coord c) (hO c) (hU c)
      (hCoord c) (hψU c) (hCoordO c) (hLeft c) (hRight c) rows hRowsSm hRowsLU s
  obtain ⟨_hFinite,_hFiniteJet,_hValSum,_hJetSum,_hSmooth,hTermwise,hLocal,hLocalJet,
      _hGeneralTail,hCatalogueTail,hGeometric⟩ := hEach s
  have hActSmooth : ContDiffOn ℝ ∞ actual (O c) :=
    (((VQ.gradient pi (A c)).2.2.comp (patchedConeFrame_contMDiff K (ne_of_gt hν) 1 s)
      ).comp_contMDiffOn (hψ c)).contDiffOn
  have hJetEq (k : ℕ) : EqOn (iteratedFDerivWithin ℝ k row (O c))
      (iteratedFDerivWithin ℝ k actual (O c)) (O c) := by
    intro x hx
    exact iteratedFDerivWithin_congr hEq hx k
  refine ⟨hEq,hActSmooth,?_,locally_uniform_native_limit_congr_on_chart (hO c) hLocal hEq,
    ?_,?_,?_⟩
  · intro j x hx
    exact (hJetEq j hx).symm.trans (hTermwise j x hx)
  · intro j
    exact locally_uniform_native_limit_congr_on_chart (hO c) (hLocalJet j) (hJetEq j)
  · intro n j m x hx
    rw [← hJetEq j ((hD c n).2 hx)]
    exact hCatalogueTail n j m x hx
  · intro n j m hm x hx
    rw [← hJetEq j ((hD c n).2 hx)]
    exact hGeometric n j m hm x hx

end KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient
