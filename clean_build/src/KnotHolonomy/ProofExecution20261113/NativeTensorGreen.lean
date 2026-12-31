import KnotHolonomy.ProofExecution20261113.NativeTensorComponents
import KnotHolonomy.ProofExecution20261113.NativeFrameGreen

noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.HigherCovariantJets
open KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
open KnotHolonomy.ProofExecution20261113.NativeTensorComponents
open KnotHolonomy.ProofExecution20261113.NativeFrameGreen
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "NATIVE_TENSOR_GREEN:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.NativeTensorGreen

abbrev Word (r : ℕ) := Fin r → Fin 3
abbrev TestFamily (K : Representative) (r : ℕ) := Word r → ConeSmoothSection K HilbertSU2

private def wordEquiv (r : ℕ) : Word (r + 1) ≃ Fin 3 × Word r where
  toFun a := (a 0, fun j => a j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv a := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  right_inv p := by
    cases p
    rfl

variable (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
variable (hA : ∀ p v, A p v ∈ su2)
variable (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
  (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:ADJOINT_BEGIN:NOT_PASS"; err.flush
def tensorAdjoint (r : ℕ) (psi : TestFamily K (r + 1)) : TestFamily K r := by
  classical
  exact fun gamma =>
    -(∑ i : Fin 3, testDivergence K nu hnu A hA hreg i (psi (Fin.cons i gamma))) -
      (∑ i : Fin 3, ∑ beta : Word r, ∑ j : Fin r, ∑ l : Fin 3,
        if Function.update beta j l = gamma then
          coneSmoothSectionMultiply K (correctionCoefficient K nu hnu i (beta j) l)
            (correctionCoefficient_smooth K nu hnu i (beta j) l) (psi (Fin.cons i beta))
        else 0)

private theorem section_sum_apply {ι : Type} [Fintype ι]
    (f : ι → ConeSmoothSection K HilbertSU2) (q : Complement K) :
    (∑ i, f i) q = ∑ i, f i q := by
  have h := map_sum (ContMDiffSection.coeAddHom (𝓡 3) HilbertSU2 ∞
    (Bundle.Trivial (Complement K) HilbertSU2)) f Finset.univ
  simpa only [ContMDiffSection.coeAddHom_apply, Finset.sum_apply] using congrFun h q

theorem tensorAdjoint_full_value (r : ℕ) (psi : TestFamily K (r + 1)) :
    (fun gamma q => tensorAdjoint K nu hnu A hA hreg r psi gamma q) =
    fun gamma q =>
      -(∑ i : Fin 3, testDivergence K nu hnu A hA hreg i (psi (Fin.cons i gamma)) q) -
      (∑ i : Fin 3, ∑ beta : Word r, ∑ j : Fin r, ∑ l : Fin 3,
        if Function.update beta j l = gamma then
          correctionCoefficient K nu hnu i (beta j) l q • psi (Fin.cons i beta) q
        else 0) := by
  classical
  funext gamma q
  simp only [tensorAdjoint, ContMDiffSection.coe_sub, ContMDiffSection.coe_neg,
    Pi.sub_apply, Pi.neg_apply, section_sum_apply, coneSmoothSectionMultiply_apply]
  apply congrArg₂ HSub.hSub rfl
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro beta hb
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l hl
  split <;> simp_all

run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:ADJOINT_END:NOT_PASS"; err.flush
run_cmd Lean.logInfo "NATIVE_TENSOR_GREEN:ADJOINT_NOT_PASS"

run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:SUPPORT_BEGIN:NOT_PASS"; err.flush
theorem tensorAdjoint_tsupport_subset (r : ℕ) (psi : TestFamily K (r + 1)) (gamma : Word r) :
    tsupport (fun q => tensorAdjoint K nu hnu A hA hreg r psi gamma q) ⊆
      ⋃ alpha : Word (r + 1), tsupport (fun q => psi alpha q) := by
  classical
  apply closure_minimal
  · intro q hq
    by_contra hnot
    have hp (alpha : Word (r + 1)) : psi alpha q = 0 := by
      have hn : q ∉ tsupport (fun q => psi alpha q) := by
        intro h
        exact hnot (mem_iUnion.mpr ⟨alpha, h⟩)
      exact (notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds
    have hd (i : Fin 3) : testDivergence K nu hnu A hA hreg i (psi (Fin.cons i gamma)) q = 0 := by
      have hn : q ∉ tsupport (fun q => psi (Fin.cons i gamma) q) := by
        intro h
        exact hnot (mem_iUnion.mpr ⟨Fin.cons i gamma, h⟩)
      have hn' : q ∉ tsupport (fun q => testDivergence K nu hnu A hA hreg i
          (psi (Fin.cons i gamma)) q) := fun h => hn
            (testDivergence_tsupport_subset K nu hnu A hA hreg i _ h)
      exact (notMem_tsupport_iff_eventuallyEq.mp hn').self_of_nhds
    have hf := congrFun (congrFun (tensorAdjoint_full_value K nu hnu A hA hreg r psi) gamma) q
    simp only [hd, hp, smul_zero, ite_self, Finset.sum_const_zero, neg_zero, sub_self] at hf
    exact hq hf
  · exact isClosed_iUnion_of_finite (fun _ => isClosed_tsupport _)

theorem tensorAdjoint_hasCompactSupport (r : ℕ) (psi : TestFamily K (r + 1))
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q)) (gamma : Word r) :
    HasCompactSupport (fun q => tensorAdjoint K nu hnu A hA hreg r psi gamma q) := by
  classical
  have hc : IsCompact (⋃ alpha : Word (r + 1), tsupport (fun q => psi alpha q)) :=
    isCompact_iUnion (fun alpha => hpsi alpha)
  exact hc.of_isClosed_subset (isClosed_tsupport _)
    (tensorAdjoint_tsupport_subset K nu hnu A hA hreg r psi gamma)

run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:SUPPORT_END:NOT_PASS"; err.flush
run_cmd Lean.logInfo "NATIVE_TENSOR_GREEN:SUPPORT_NOT_PASS"

run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:HELPERS_BEGIN:NOT_PASS"; err.flush
private theorem compact_pairing_integrable (hpos : 0 < nu)
    (sigma psi : ConeSmoothSection K HilbertSU2)
    (hpsi : HasCompactSupport (fun q => psi q)) :
    Integrable (fun q => ⟪sigma q, psi q⟫_ℝ) (patchedConeMeasure K nu) := by
  let : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hpos
  have hc : Continuous (fun q => ⟪sigma q, psi q⟫_ℝ) :=
    (sigma.contMDiff.inner_bundle psi.contMDiff).continuous
  have hs : HasCompactSupport (fun q => ⟪sigma q, psi q⟫_ℝ) := by
    apply hpsi.mono
    intro q hq
    contrapose! hq
    simp only [mem_support, not_not] at hq ⊢
    simp [hq]
  exact hc.integrable_of_hasCompactSupport hs

private theorem word_sum_cons (r : ℕ) (f : Word (r + 1) → ℝ) :
    (∑ alpha : Word (r + 1), f alpha) =
      ∑ i : Fin 3, ∑ beta : Word r, f (Fin.cons i beta) := by
  classical
  calc
    (∑ alpha : Word (r + 1), f alpha) =
        ∑ p : Fin 3 × Word r, f (Fin.cons p.1 p.2) := by
      apply Fintype.sum_equiv (wordEquiv r)
      intro alpha
      congr 1
      exact (wordEquiv r).left_inv alpha |>.symm
    _ = ∑ i : Fin 3, ∑ beta : Word r, f (Fin.cons i beta) := by
      rw [Fintype.sum_prod_type]


private theorem correction_test_compact (r : ℕ) (psi : TestFamily K (r + 1))
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q))
    (i : Fin 3) (beta : Word r) (j : Fin r) (l : Fin 3) :
    HasCompactSupport (fun q =>
      coneSmoothSectionMultiply K (correctionCoefficient K nu hnu i (beta j) l)
        (correctionCoefficient_smooth K nu hnu i (beta j) l) (psi (Fin.cons i beta)) q) := by
  apply (hpsi (Fin.cons i beta)).mono
  intro q hq
  contrapose! hq
  simp only [mem_support, not_not] at hq ⊢
  simp [hq]

private theorem sum_update_indicator (r : ℕ) (beta : Word r) (j : Fin r) (l : Fin 3)
    (a : ℝ) : (∑ gamma : Word r, if Function.update beta j l = gamma then a else 0) = a := by
  classical
  simp

private theorem sum_update_transpose (r : ℕ) (a : Fin 3 → Word r → Fin r → Fin 3 → ℝ) :
    (∑ gamma : Word r, ∑ i : Fin 3, ∑ beta : Word r, ∑ j : Fin r, ∑ l : Fin 3,
      if Function.update beta j l = gamma then a i beta j l else 0) =
    ∑ i : Fin 3, ∑ beta : Word r, ∑ j : Fin r, ∑ l : Fin 3, a i beta j l := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro beta hb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  exact sum_update_indicator r beta j l (a i beta j l)

private theorem first_component_pairing (r : ℕ)
    (T : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) r)
    (hT : SmoothTensor HilbertSU2 T) (psi : TestFamily K (r + 1))
    (i : Fin 3) (beta : Word r) (q : Complement K) :
    ⟪firstTensor HilbertSU2 (BoundaryConeMetric.metric K nu hnu)
      (BoundaryOrbifoldSobolev.normConnection K A hA) T hT q
      (Fin.cons (patchedConeFrame K nu (1 : Circle) q i)
        (fun j => patchedConeFrame K nu (1 : Circle) q (beta j))),
      psi (Fin.cons i beta) q⟫_ℝ =
    ⟪nativeSmoothD0 (BoundaryOrbifoldSobolev.normConnection K A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
      (component K nu hnu T hT beta) q (patchedConeFrame K nu (1 : Circle) q i),
      psi (Fin.cons i beta) q⟫_ℝ -
    ∑ j : Fin r, ∑ l : Fin 3,
      ⟪component K nu hnu T hT (Function.update beta j l) q,
        correctionCoefficient K nu hnu i (beta j) l q • psi (Fin.cons i beta) q⟫_ℝ := by
  rw [firstTensor_component_formula K nu hnu T hT A hA hreg i beta q]
  simp only [inner_sub_left, sum_inner, real_inner_smul_left, real_inner_smul_right]
run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:HELPERS_END:NOT_PASS"; err.flush
run_cmd Lean.logInfo "NATIVE_TENSOR_GREEN:HELPERS_NOT_PASS"

run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:TENSOR_IBP_BEGIN:NOT_PASS"; err.flush
theorem tensor_green_integral (hpos : 0 < nu) (r : ℕ)
    (T : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) r)
    (hT : SmoothTensor HilbertSU2 T) (psi : TestFamily K (r + 1))
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q)) :
    let f := fun q => ∑ alpha : Word (r + 1),
      ⟪firstTensor HilbertSU2 (BoundaryConeMetric.metric K nu hnu)
        (BoundaryOrbifoldSobolev.normConnection K A hA) T hT q
        (fun j => patchedConeFrame K nu (1 : Circle) q (alpha j)), psi alpha q⟫_ℝ
    let g := fun q => ∑ gamma : Word r,
      ⟪T q (fun j => patchedConeFrame K nu (1 : Circle) q (gamma j)),
        tensorAdjoint K nu hnu A hA hreg r psi gamma q⟫_ℝ
    Integrable f (patchedConeMeasure K nu) ∧ Integrable g (patchedConeMeasure K nu) ∧
      (∫ q, f q ∂patchedConeMeasure K nu) = ∫ q, g q ∂patchedConeMeasure K nu := by
  classical
  dsimp only
  let mu := patchedConeMeasure K nu
  let sigma := component K nu hnu T hT
  let d (i : Fin 3) (beta : Word r) : Complement K → ℝ := fun q =>
    ⟪nativeSmoothD0 (BoundaryOrbifoldSobolev.normConnection K A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) (sigma beta) q
      (patchedConeFrame K nu (1 : Circle) q i), psi (Fin.cons i beta) q⟫_ℝ
  let v (i : Fin 3) (beta : Word r) : Complement K → ℝ := fun q =>
    ⟪sigma beta q, testDivergence K nu hnu A hA hreg i (psi (Fin.cons i beta)) q⟫_ℝ
  let c (i : Fin 3) (beta : Word r) (j : Fin r) (l : Fin 3) : Complement K → ℝ := fun q =>
    ⟪sigma (Function.update beta j l) q,
      correctionCoefficient K nu hnu i (beta j) l q • psi (Fin.cons i beta) q⟫_ℝ
  have hg (i : Fin 3) (beta : Word r) : Integrable (d i beta) mu ∧
      Integrable (v i beta) mu ∧ (∫ q, d i beta q ∂mu) = -(∫ q, v i beta q ∂mu) := by
    have h := frame_green_integral K nu hpos A hA hreg (sigma beta)
      (psi (Fin.cons i beta)) (hpsi (Fin.cons i beta)) i
    simpa only [d, v, mu, nativeSmoothD0_apply] using h
  have hc (i : Fin 3) (beta : Word r) (j : Fin r) (l : Fin 3) :
      Integrable (c i beta j l) mu := by
    have h := compact_pairing_integrable K nu hpos (sigma (Function.update beta j l))
      (coneSmoothSectionMultiply K (correctionCoefficient K nu hnu i (beta j) l)
        (correctionCoefficient_smooth K nu hnu i (beta j) l) (psi (Fin.cons i beta)))
      (correction_test_compact K nu hnu r psi hpsi i beta j l)
    simpa only [c, mu, coneSmoothSectionMultiply_apply] using h
  have hci (i : Fin 3) (beta : Word r) :
      Integrable (fun q => ∑ j : Fin r, ∑ l : Fin 3, c i beta j l q) mu := by
    apply integrable_finsetSum
    intro j hj
    apply integrable_finsetSum
    intro l hl
    exact hc i beta j l
  have hf_point (q : Complement K) :
      (∑ alpha : Word (r + 1),
        ⟪firstTensor HilbertSU2 (BoundaryConeMetric.metric K nu hnu)
          (BoundaryOrbifoldSobolev.normConnection K A hA) T hT q
          (fun j => patchedConeFrame K nu (1 : Circle) q (alpha j)), psi alpha q⟫_ℝ) =
      ∑ i : Fin 3, ∑ beta : Word r, (d i beta q - ∑ j : Fin r, ∑ l : Fin 3, c i beta j l q) := by
    rw [word_sum_cons]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro beta hb
    have hframe : (fun j : Fin (r + 1) => patchedConeFrame K nu (1 : Circle) q ((Fin.cons i beta : Word (r + 1)) j)) =
        Fin.cons (patchedConeFrame K nu (1 : Circle) q i)
          (fun j => patchedConeFrame K nu (1 : Circle) q (beta j)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> rfl
    rw [hframe]
    simpa only [d, c, sigma] using
      first_component_pairing K nu hnu A hA hreg r T hT psi i beta q
  have hg_point (q : Complement K) :
      (∑ gamma : Word r,
        ⟪T q (fun j => patchedConeFrame K nu (1 : Circle) q (gamma j)),
          tensorAdjoint K nu hnu A hA hreg r psi gamma q⟫_ℝ) =
      -(∑ i : Fin 3, ∑ beta : Word r, v i beta q) -
        ∑ i : Fin 3, ∑ beta : Word r, ∑ j : Fin r, ∑ l : Fin 3, c i beta j l q := by
    change (∑ gamma : Word r, ⟪sigma gamma q,
        tensorAdjoint K nu hnu A hA hreg r psi gamma q⟫_ℝ) = _
    simp only [congrFun (congrFun (tensorAdjoint_full_value K nu hnu A hA hreg r psi) _) q,
      inner_sub_right, inner_neg_right, inner_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp only [v, c]
    rw [← sum_update_transpose r]
    simp only [apply_ite, inner_zero_right]
    apply congrArg (fun z : ℝ => -(∑ i : Fin 3, ∑ beta : Word r, v i beta q) - z)
    apply Finset.sum_congr rfl
    intro gamma hgamma
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro beta hb
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    split_ifs with heq <;> simp only [heq]
  have hfi : Integrable (fun q => ∑ i : Fin 3, ∑ beta : Word r,
      (d i beta q - ∑ j : Fin r, ∑ l : Fin 3, c i beta j l q)) mu := by
    apply integrable_finsetSum
    intro i hi
    apply integrable_finsetSum
    intro beta hb
    exact (hg i beta).1.sub (hci i beta)
  have hvi : Integrable (fun q => ∑ i : Fin 3, ∑ beta : Word r, v i beta q) mu := by
    apply integrable_finsetSum
    intro i hi
    apply integrable_finsetSum
    intro beta hb
    exact (hg i beta).2.1
  have hci' : Integrable (fun q => ∑ i : Fin 3, ∑ beta : Word r,
      ∑ j : Fin r, ∑ l : Fin 3, c i beta j l q) mu := by
    apply integrable_finsetSum
    intro i hi
    apply integrable_finsetSum
    intro beta hb
    exact hci i beta
  have hsum : (∫ q, (∑ i : Fin 3, ∑ beta : Word r,
      (d i beta q - ∑ j : Fin r, ∑ l : Fin 3, c i beta j l q)) ∂mu) =
      ∫ q, (-(∑ i : Fin 3, ∑ beta : Word r, v i beta q) -
        ∑ i : Fin 3, ∑ beta : Word r, ∑ j : Fin r, ∑ l : Fin 3, c i beta j l q) ∂mu := by
    simp_rw [Finset.sum_sub_distrib]
    rw [integral_sub]
    · have hh := integral_sub hvi.neg hci'
      change (∫ q, -(∑ i : Fin 3, ∑ beta : Word r, v i beta q) -
        ∑ i : Fin 3, ∑ beta : Word r, ∑ j : Fin r, ∑ l : Fin 3, c i beta j l q ∂mu) = _ at hh
      simp only [Pi.neg_apply] at hh
      rw [hh, integral_neg]
      congr 1
      rw [integral_finsetSum]
      · simp_rw [integral_finsetSum _ (fun beta _ => (hg _ beta).1), (hg _ _).2.2]
        simp [Finset.sum_neg_distrib]
        symm
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun beta _ => (hg i beta).2.1))]
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finsetSum _ (fun beta _ => (hg i beta).2.1)]
      · intro i hi
        apply integrable_finsetSum
        intro beta hb
        exact (hg i beta).1
    · apply integrable_finsetSum
      intro i hi
      apply integrable_finsetSum
      intro beta hb
      exact (hg i beta).1
    · exact hci'
  refine ⟨?_, ?_, ?_⟩
  · exact hfi.congr (Filter.Eventually.of_forall (fun q => (hf_point q).symm))
  · exact (hvi.neg.sub hci').congr (Filter.Eventually.of_forall (fun q => (hg_point q).symm))
  · simp_rw [hf_point, hg_point]
    exact hsum

run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:TENSOR_IBP_END:NOT_PASS"; err.flush
run_cmd Lean.logInfo "NATIVE_TENSOR_GREEN:TENSOR_IBP_NOT_PASS"

private theorem scalarJet_succ_field (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (u : SmoothExtended K) (k : ℕ) :
    scalarJetTensor K n hn A hA hreg u (k + 1) =
      (fun q => firstTensor HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn)
        (BoundaryOrbifoldSobolev.normConnection K A hA) (scalarJetTensor K n hn A hA hreg u k)
        (scalarJetTensor_smooth K n hn A hA hreg u k) q) := by
  rfl

private theorem oneJet_succ_field (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (u : SmoothExtended K) (k : ℕ) :
    oneJetTensor K n hn A hA hreg u (k + 1) =
      (fun q => firstTensor HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn)
        (BoundaryOrbifoldSobolev.normConnection K A hA) (oneJetTensor K n hn A hA hreg u k)
        (oneJetTensor_smooth K n hn A hA hreg u k) q) := by
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:SCALAR_JET_BEGIN:NOT_PASS"; err.flush
theorem scalarJet_green_integral (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (u : SmoothExtended K) (k : ℕ) (psi : TestFamily K (tensorRank 0 k + 1))
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q)) :
    let f := fun q => ∑ alpha : Word (tensorRank 0 k + 1),
      ⟪scalarJetTensor K n hn A hA hreg u (k + 1) q
        (fun j => patchedConeFrame K (n : ℝ) (1 : Circle) q (alpha j)), psi alpha q⟫_ℝ
    let g := fun q => ∑ gamma : Word (tensorRank 0 k),
      ⟪scalarJetTensor K n hn A hA hreg u k q
        (fun j => patchedConeFrame K (n : ℝ) (1 : Circle) q (gamma j)),
        tensorAdjoint K (n : ℝ) hn A hA hreg (tensorRank 0 k) psi gamma q⟫_ℝ
    Integrable f (patchedConeMeasure K (n : ℝ)) ∧ Integrable g (patchedConeMeasure K (n : ℝ)) ∧
      (∫ q, f q ∂patchedConeMeasure K (n : ℝ)) = ∫ q, g q ∂patchedConeMeasure K (n : ℝ) := by
  have hn0 : n ≠ 0 := by
    intro hz
    apply hn
    simp [hz]
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have h := tensor_green_integral K (n : ℝ) hn A hA hreg hp (tensorRank 0 k)
    (scalarJetTensor K n hn A hA hreg u k) (scalarJetTensor_smooth K n hn A hA hreg u k)
    psi hpsi
  dsimp only at h ⊢
  rw [scalarJet_succ_field K A hA hreg n hn u k]
  exact h

run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:ONE_JET_BEGIN:NOT_PASS"; err.flush
theorem oneJet_green_integral (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (u : SmoothExtended K) (k : ℕ) (psi : TestFamily K (tensorRank 1 k + 1))
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q)) :
    let f := fun q => ∑ alpha : Word (tensorRank 1 k + 1),
      ⟪oneJetTensor K n hn A hA hreg u (k + 1) q
        (fun j => patchedConeFrame K (n : ℝ) (1 : Circle) q (alpha j)), psi alpha q⟫_ℝ
    let g := fun q => ∑ gamma : Word (tensorRank 1 k),
      ⟪oneJetTensor K n hn A hA hreg u k q
        (fun j => patchedConeFrame K (n : ℝ) (1 : Circle) q (gamma j)),
        tensorAdjoint K (n : ℝ) hn A hA hreg (tensorRank 1 k) psi gamma q⟫_ℝ
    Integrable f (patchedConeMeasure K (n : ℝ)) ∧ Integrable g (patchedConeMeasure K (n : ℝ)) ∧
      (∫ q, f q ∂patchedConeMeasure K (n : ℝ)) = ∫ q, g q ∂patchedConeMeasure K (n : ℝ) := by
  have hn0 : n ≠ 0 := by
    intro hz
    apply hn
    simp [hz]
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have h := tensor_green_integral K (n : ℝ) hn A hA hreg hp (tensorRank 1 k)
    (oneJetTensor K n hn A hA hreg u k) (oneJetTensor_smooth K n hn A hA hreg u k)
    psi hpsi
  dsimp only at h ⊢
  rw [oneJet_succ_field K A hA hreg n hn u k]
  exact h

run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:JETS_END:NOT_PASS"; err.flush
run_cmd Lean.logInfo "NATIVE_TENSOR_GREEN:SOURCE_JETS_NOT_PASS"
run_cmd do let err ← IO.getStderr; err.putStrLn "TG_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.NativeTensorGreen
run_cmd Lean.logInfo "NATIVE_TENSOR_GREEN:SOURCE_EOF_NOT_PASS"










