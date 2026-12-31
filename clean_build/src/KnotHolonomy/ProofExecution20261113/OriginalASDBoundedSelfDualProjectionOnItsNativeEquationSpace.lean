import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace

universe u

open scoped Matrix

open private dualOrderedPair prependToPair prependToPair_surj cons_prependToPair
  literalAppendPair literalAppendPair_eq metricOrientationSign chartOrientation_regular
  alternateForm alternateTensorCLM alternateTensor_value pairSwap pair_vector swap_pair_value
  actualTangentNorm actualTangentNormed actualTangentFinite
  hodgeProjectionAt hodgeProjectionAt_value fiberTailProjection_CFC_rows
  from KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout

attribute [local instance] actualTangentNorm actualTangentNormed actualTangentFinite

section OrderedCoefficientProjection

private abbrev Index4 := Fin 4
private abbrev OrderedPair := Index4 × Index4

private theorem dualOrderedPair_involutive : Involutive dualOrderedPair := by
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

private def dualOrderedEquiv : Equiv.Perm OrderedPair :=
  ⟨dualOrderedPair, dualOrderedPair, dualOrderedPair_involutive, dualOrderedPair_involutive⟩

private def swapOrderedEquiv : Equiv.Perm OrderedPair := Equiv.prodComm Index4 Index4

private abbrev IndexWord (k : ℕ) := Fin (CovariantSobolev.tensorRank 2 k) → Index4

private def lastPairAction (f : OrderedPair → OrderedPair) : ∀ k, IndexWord k → IndexWord k
  | 0, v => ![(f (v (0 : Fin 2), v (1 : Fin 2))).1, (f (v (0 : Fin 2), v (1 : Fin 2))).2]
  | k + 1, v => Fin.cons (v (0 : Fin (CovariantSobolev.tensorRank 2 k + 1)))
      (lastPairAction f k (Fin.tail v))

private theorem lastPairAction_id (k : ℕ) (v : IndexWord k) :
    lastPairAction id k v = v := by
  induction k with
  | zero =>
    funext j
    fin_cases j <;> rfl
  | succ k ih =>
    change (Fin (CovariantSobolev.tensorRank 2 k + 1) → Index4) at v
    change Fin.cons (v 0) (lastPairAction id k (Fin.tail v)) = v
    rw [ih, Fin.cons_self_tail]

private theorem lastPairAction_comp (f g : OrderedPair → OrderedPair)
    (k : ℕ) (v : IndexWord k) :
    lastPairAction f k (lastPairAction g k v) = lastPairAction (f ∘ g) k v := by
  induction k with
  | zero =>
    funext j
    fin_cases j <;> rfl
  | succ k ih =>
    change (Fin (CovariantSobolev.tensorRank 2 k + 1) → Index4) at v
    rw [← Fin.cons_self_tail v]
    simp only [lastPairAction, Fin.cons_zero, Fin.tail_cons]
    rw [ih]

private def lastPairWordEquiv (e : Equiv.Perm OrderedPair) (k : ℕ) :
    Equiv.Perm (IndexWord k) where
  toFun := lastPairAction e k
  invFun := lastPairAction e.symm k
  left_inv v := by
    rw [lastPairAction_comp, show (e.symm ∘ e : OrderedPair → OrderedPair) = id by
      funext i
      exact e.symm_apply_apply i, lastPairAction_id]
  right_inv v := by
    rw [lastPairAction_comp, show (e ∘ e.symm : OrderedPair → OrderedPair) = id by
      funext i
      exact e.apply_symm_apply i, lastPairAction_id]

private abbrev CoeffJet (k r : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) 2 k
private abbrev CoeffIndex (k r : ℕ) := CovariantSobolev.JetIndex (n := 4) (r := r) 2 k

private def pairReadIsometry (e : Equiv.Perm OrderedPair) (k r : ℕ) :
    CoeffJet k r ≃ₗᵢ[ℝ] CoeffJet k r :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.prodCongr (lastPairWordEquiv e k) (Equiv.refl (Fin r))).symm

private theorem pairReadIsometry_value (e : Equiv.Perm OrderedPair) (k r : ℕ)
    (v : CoeffJet k r) (j : CoeffIndex k r) :
    (pairReadIsometry e k r v).ofLp j = v.ofLp (lastPairAction e k j.1, j.2) := by
  rfl

private def pairRead (e : Equiv.Perm OrderedPair) (k r : ℕ) :
    CoeffJet k r →L[ℝ] CoeffJet k r :=
  (pairReadIsometry e k r).toContinuousLinearEquiv.toContinuousLinearMap

private def alternateRead (k r : ℕ) : CoeffJet k r →L[ℝ] CoeffJet k r :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (CoeffJet k r) - pairRead swapOrderedEquiv k r)

private def projectedRead (s : ℝ) (k r : ℕ) : CoeffJet k r →L[ℝ] CoeffJet k r :=
  (1 / 2 : ℝ) • (alternateRead k r +
    s • (pairRead dualOrderedEquiv k r).comp (alternateRead k r))

private theorem alternateRead_contracts (k r : ℕ) (v : CoeffJet k r) :
    ‖alternateRead k r v‖ ≤ ‖v‖ := by
  have hP : ‖pairRead swapOrderedEquiv k r v‖ = ‖v‖ :=
    (pairReadIsometry swapOrderedEquiv k r).norm_map v
  change ‖(1 / 2 : ℝ) • (v - pairRead swapOrderedEquiv k r v)‖ ≤ ‖v‖
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  have h := norm_sub_le v (pairRead swapOrderedEquiv k r v)
  rw [hP] at h
  linarith

private theorem projectedRead_contracts {s : ℝ} (hs : ‖s‖ ≤ 1)
    (k r : ℕ) (v : CoeffJet k r) :
    ‖projectedRead s k r v‖ ≤ ‖v‖ := by
  let w := alternateRead k r v
  let U := pairRead dualOrderedEquiv k r
  change ‖(1 / 2 : ℝ) • (w + s • U w)‖ ≤ ‖v‖
  have hU : ‖U w‖ = ‖w‖ := (pairReadIsometry dualOrderedEquiv k r).norm_map w
  have hm : ‖s • U w‖ ≤ ‖w‖ := by
    rw [norm_smul, hU]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hs (norm_nonneg w)
  have h := (norm_add_le w (s • U w)).trans (add_le_add_right hm _)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  linarith [alternateRead_contracts k r v]

private theorem lastPairAction_prepend (S : OrderedPair → OrderedPair) (k : ℕ)
    (p : Fin k → Fin 4) (i j : Fin 4) :
    lastPairAction S k (prependToPair k p i j) =
      prependToPair k p (S (i,j)).1 (S (i,j)).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Fin.cons_self_tail p]
    simp only [cons_prependToPair, lastPairAction, Fin.cons_zero, Fin.tail_cons, ih]

private theorem alternateRead_row (k r : ℕ) (x : CoeffJet k r)
    (p : Fin k → Fin 4) (i j : Fin 4) (l : Fin r) :
    (alternateRead k r x).ofLp (prependToPair k p i j,l) =
      (1/2 : ℝ) * (x.ofLp (prependToPair k p i j,l) - x.ofLp (prependToPair k p j i,l)) := by
  simp only [alternateRead, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hSwap : (pairRead swapOrderedEquiv k r x).ofLp (prependToPair k p i j,l) =
      x.ofLp (prependToPair k p j i,l) := by
    change (pairReadIsometry swapOrderedEquiv k r x).ofLp _ = _
    rw [pairReadIsometry_value, lastPairAction_prepend]
    rfl
  rw [hSwap]

private theorem projectedRead_row (s : ℝ) (k r : ℕ) (x : CoeffJet k r)
    (p : Fin k → Fin 4) (i j : Fin 4) (l : Fin r) :
    let a (a b : Fin 4) := (1/2 : ℝ) *
      (x.ofLp (prependToPair k p a b,l) - x.ofLp (prependToPair k p b a,l))
    let d := dualOrderedPair (i,j)
    (projectedRead s k r x).ofLp (prependToPair k p i j,l) =
      (1/2 : ℝ) * (a i j + s * a d.1 d.2) := by
  intro a d
  let y := alternateRead k r x
  have hDual : (pairRead dualOrderedEquiv k r y).ofLp (prependToPair k p i j,l) =
      y.ofLp (prependToPair k p d.1 d.2,l) := by
    change (pairReadIsometry dualOrderedEquiv k r y).ofLp _ = _
    rw [pairReadIsometry_value, lastPairAction_prepend]
    rfl
  change ((1/2 : ℝ) • (y + s • pairRead dualOrderedEquiv k r y)).ofLp _ = _
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hDual]
  unfold y a
  rw [alternateRead_row, alternateRead_row]


end OrderedCoefficientProjection

section MeasuredCoefficientProjection

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}
variable {s : P → ℝ}

private theorem projectedRead_memLp (hs : AEMeasurable s μ) (hb : ∀ q, ‖s q‖ ≤ 1)
    (k r : ℕ) (v : Lp (CoeffJet k r) 2 μ) :
    MemLp (fun q => projectedRead (s q) k r (v q)) 2 μ := by
  have hv := (Lp.memLp v).aestronglyMeasurable
  have hA := (alternateRead k r).continuous.comp_aestronglyMeasurable hv
  have hU := (pairRead dualOrderedEquiv k r).continuous.comp_aestronglyMeasurable hA
  have hM := (hA.add (hs.aestronglyMeasurable.smul hU)).const_smul (1 / 2 : ℝ)
  refine (Lp.memLp v).mono ?_ (Filter.Eventually.of_forall fun q =>
    projectedRead_contracts (hb q) k r (v q))
  convert hM using 1
  funext q
  rfl

private def projectSlotFun (hs : AEMeasurable s μ) (hb : ∀ q, ‖s q‖ ≤ 1)
    (k r : ℕ) (v : Lp (CoeffJet k r) 2 μ) : Lp (CoeffJet k r) 2 μ :=
  (projectedRead_memLp hs hb k r v).toLp _

private theorem projectSlotFun_ae (hs : AEMeasurable s μ) (hb : ∀ q, ‖s q‖ ≤ 1)
    (k r : ℕ) (v : Lp (CoeffJet k r) 2 μ) :
    (fun q => projectSlotFun hs hb k r v q) =ᵐ[μ]
      (fun q => projectedRead (s q) k r (v q)) :=
  (projectedRead_memLp hs hb k r v).coeFn_toLp

private def projectSlot (hs : AEMeasurable s μ) (hb : ∀ q, ‖s q‖ ≤ 1)
    (k r : ℕ) : Lp (CoeffJet k r) 2 μ →ₗ[ℝ] Lp (CoeffJet k r) 2 μ where
  toFun := projectSlotFun hs hb k r
  map_add' v w := by
    apply Lp.ext
    filter_upwards [projectSlotFun_ae hs hb k r (v+w), projectSlotFun_ae hs hb k r v,
      projectSlotFun_ae hs hb k r w, Lp.coeFn_add v w,
      Lp.coeFn_add (projectSlotFun hs hb k r v) (projectSlotFun hs hb k r w)]
      with q hvw hv hw hq hsum
    simp only [Pi.add_apply] at hq hsum
    rw [hvw, hq, hsum, hv, hw, map_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [projectSlotFun_ae hs hb k r (c • v), projectSlotFun_ae hs hb k r v,
      Lp.coeFn_smul c v, Lp.coeFn_smul c (projectSlotFun hs hb k r v)]
      with q hcv hv hq hsmul
    simp only [Pi.smul_apply] at hq hsmul
    change projectSlotFun hs hb k r (c • v) q = (c • projectSlotFun hs hb k r v) q
    rw [hcv, hq, hsmul, hv, map_smul]

private theorem projectSlot_norm (hs : AEMeasurable s μ) (hb : ∀ q, ‖s q‖ ≤ 1)
    (k r : ℕ) (v : Lp (CoeffJet k r) 2 μ) : ‖projectSlot hs hb k r v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [projectSlotFun_ae hs hb k r v] with q hq
  change ‖projectSlotFun hs hb k r v q‖ ≤ ‖v q‖
  rw [hq]
  exact projectedRead_contracts (hb q) k r (v q)

private abbrev CoeffProduct (μ : Measure P) (m r : ℕ) :=
  PiLp 2 (fun j : Fin (m + 1) => Lp (CoeffJet (j : ℕ) r) 2 μ)

private def projectProductLinear (hs : AEMeasurable s μ) (hb : ∀ q, ‖s q‖ ≤ 1)
    (m r : ℕ) : CoeffProduct μ m r →ₗ[ℝ] CoeffProduct μ m r where
  toFun v := WithLp.toLp 2 fun j => projectSlot hs hb (j : ℕ) r (v.ofLp j)
  map_add' v w := by
    apply (WithLp.equiv _ _).injective
    funext j
    exact (projectSlot hs hb (j : ℕ) r).map_add (v.ofLp j) (w.ofLp j)
  map_smul' c v := by
    apply (WithLp.equiv _ _).injective
    funext j
    exact (projectSlot hs hb (j : ℕ) r).map_smul c (v.ofLp j)

private theorem projectProductLinear_norm (hs : AEMeasurable s μ) (hb : ∀ q, ‖s q‖ ≤ 1)
    (m r : ℕ) (v : CoeffProduct μ m r) :
    ‖projectProductLinear hs hb m r v‖ ≤ ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  change ‖projectSlot hs hb (j : ℕ) r (v.ofLp j)‖ ^ 2 ≤ ‖v.ofLp j‖ ^ 2
  exact pow_le_pow_left₀ (norm_nonneg _) (projectSlot_norm hs hb (j : ℕ) r (v.ofLp j)) 2

private def projectProduct (hs : AEMeasurable s μ) (hb : ∀ q, ‖s q‖ ≤ 1)
    (m r : ℕ) : CoeffProduct μ m r →L[ℝ] CoeffProduct μ m r :=
  (projectProductLinear hs hb m r).mkContinuous 1 fun v => by
    simpa only [one_mul] using projectProductLinear_norm hs hb m r v

private theorem projectProduct_ae (hs : AEMeasurable s μ) (hb : ∀ q, ‖s q‖ ≤ 1)
    (m r : ℕ) (v : CoeffProduct μ m r) (j : Fin (m+1)) :
    (fun q => (projectProduct hs hb m r v).ofLp j q) =ᵐ[μ]
      (fun q => projectedRead (s q) (j : ℕ) r (v.ofLp j q)) :=
  projectSlotFun_ae hs hb (j : ℕ) r (v.ofLp j)

end MeasuredCoefficientProjection

section ActualTangentOrientation

set_option linter.style.haveILetI false
open Module

open private evaluated_top_form_basis_det chartFrameAt chartFrameAt_eq_symmL
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem metricOrientationSign_norm {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (q : ASDGeometry.Complement G) :
    ‖metricOrientationSign G q‖ ≤ 1 := by
  unfold metricOrientationSign
  split <;> norm_num

private theorem metricOrientationSign_measurable
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let Z := Model 4
    let Tan := TangentSpace (𝓡 4) (M := P)
    letI : MeasurableSpace P := borel P
    (∀ a : P, @Measurable P (Z →L[ℝ] Z) (borel P) (borel _)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
    Measurable (metricOrientationSign G) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P Z Tan
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace (Z →L[ℝ] Z) := borel _
  letI : BorelSpace (Z →L[ℝ] Z) := ⟨rfl⟩
  intro hB
  let U : P → Set P := fun a => (extChartAt (𝓡 4) a).source
  have hU (a : P) : IsOpen (U a) := isOpen_extChartAt_source a
  obtain ⟨centers,hcenters,hcover⟩ := isLindelof_univ.elim_countable_subcover U hU
    (fun a _ => Set.mem_iUnion.mpr ⟨a, mem_extChartAt_source a⟩)
  letI : Countable centers := hcenters.to_subtype
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let tr (a q : P) := ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
    ((trivializationAt Z Tan q).symmL ℝ q)
  let tdet (a q : P) : ℝ := Matrix.det (fun i j : Fin 4 => (tr a q (b j)).ofLp i)
  have hdet (a : P) : Measurable (tdet a) := by
    have hC : Continuous (fun A : Z →L[ℝ] Z =>
        Matrix.det (fun i j : Fin 4 => (A (b j)).ofLp i)) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      exact (EuclideanSpace.proj i).continuous.comp (ContinuousLinearMap.apply ℝ Z (b j)).continuous
    exact hC.measurable.comp (hB a)
  have hlocal (a : P) : Measurable (fun q : U a => metricOrientationSign G q) := by
    let c := extChartAt (𝓡 4) a
    let f : U a → ℝ := fun q =>
      ASDGeometry.orientationForm G (c.symm (c q)) (chartFrame a (c q))
    have hf : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro q
      have hx : c q ∈ c.target := c.map_source q.property
      have hc : Continuous (fun q : U a => c q) :=
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_extChartAt (I := 𝓡 4) a)
      let o (z : Model 4) := ASDGeometry.orientationForm G (c.symm z) (chartFrame a z)
      have ho : ContinuousAt o ((fun q : U a => c q) q) :=
        (chartOrientation_regular G a (c q) hx).2
      exact ho.comp (f := fun q : U a => c q) hc.continuousAt
    have hEq (q : U a) :
        ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) = f q * tdet a q := by
      let A := (trivializationAt Z Tan a).continuousLinearEquivAt ℝ q
        (by simpa [U, c] using q.property)
      let B := b.map A.symm.toLinearEquiv
      have hBval (i : Fin 4) : B i = chartFrameAt a q q.property i := by
        rw [chartFrameAt_eq_symmL]
        have hqa : (q : P) ∈ (trivializationAt Z Tan a).baseSet := by
          simpa [U, c] using q.property
        change A.symm (b i) = (trivializationAt Z Tan a).symmL ℝ q (b i)
        exact congrFun ((trivializationAt Z Tan a).symm_continuousLinearEquivAt_eq (R := ℝ) hqa) (b i)
      have hF : ASDGeometry.orientationForm G q B = f q := by
        change ASDGeometry.orientationForm G q (fun i => B i) = f q
        simp only [hBval, chartFrameAt]
        have helper (x y : P) (h : x = y) (v : Fin 4 → Tan x) :
            ASDGeometry.orientationForm G y (fun i => Eq.mp (congrArg Tan h) (v i)) =
              ASDGeometry.orientationForm G x v := by
          cases h
          rfl
        exact helper _ _ (c.left_inv q.property) _
      rw [evaluated_top_form_basis_det B (ASDGeometry.orientationForm G q), hF, Basis.det_apply]
      congr 2
      ext i j
      change b.repr (A (ASDGeometry.tangentFrame G q j)) i = (tr a q (b j)).ofLp i
      have hqa : (q : P) ∈ (trivializationAt Z Tan a).baseSet := by
        simpa [U, c] using q.property
      have hqq : (q : P) ∈ (trivializationAt Z Tan q).baseSet :=
        mem_baseSet_trivializationAt _ _ _
      have hPref : ASDGeometry.tangentFrame G q j =
          (trivializationAt Z Tan q).symmL ℝ q (b j) :=
        congrFun ((trivializationAt Z Tan q).symm_continuousLinearEquivAt_eq (R := ℝ) hqq) (b j)
      have hA : (A : Tan q → Z) = (trivializationAt Z Tan a).continuousLinearMapAt ℝ q :=
        (trivializationAt Z Tan a).coe_continuousLinearEquivAt_eq (R := ℝ) hqa
      rw [show b.repr (A (ASDGeometry.tangentFrame G q j)) i =
          (A (ASDGeometry.tangentFrame G q j)).ofLp i by
        rfl, hPref]
      change ((A : Tan q → Z) ((trivializationAt Z Tan q).symmL ℝ q (b j))).ofLp i = _
      rw [hA]
      rfl
    have hMeas : Measurable (fun q : U a => f q * tdet a q) :=
      hf.measurable.mul ((hdet a).comp measurable_subtype_coe)
    have h : (fun q : U a => metricOrientationSign G q) =
        (fun q : U a => if 0 < f q * tdet a q then (1 : ℝ) else -1) := by
      funext q
      rw [metricOrientationSign, hEq q]
    rw [h]
    exact measurable_const.ite (measurableSet_lt measurable_const hMeas) measurable_const
  intro s hs
  have hSet : metricOrientationSign G ⁻¹' s =
      ⋃ a : centers, ((↑) : U a.val → P) '' ((fun q : U a.val => metricOrientationSign G q) ⁻¹' s) := by
    ext q
    constructor
    · intro hq
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ q))
      obtain ⟨hac,hqa⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨⟨a,hac⟩, ⟨⟨q,hqa⟩, hq, rfl⟩⟩
    · intro hq
      obtain ⟨a,y,hy,rfl⟩ := Set.mem_iUnion.mp hq
      exact hy
  rw [hSet]
  exact MeasurableSet.iUnion fun a => (hU a.val).measurableSet.subtype_image (hlocal a.val hs)

end ActualTangentOrientation

section ActualAlternation

set_option linter.style.haveILetI false
open Module

open private alternating_swap from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem alternateForm_of_alternating {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : X [⋀^Fin 2]→L[ℝ] V) :
    alternateForm F.toContinuousMultilinearMap = F := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [← pair_vector v]
  change alternateTensorCLM F.toContinuousMultilinearMap ![v 0,v 1] = _
  rw [alternateTensor_value, swap_pair_value]
  change (1/2 : ℝ) • (F ![v 0,v 1] - F ![v 1,v 0]) = F ![v 0,v 1]
  rw [alternating_swap F (v 0) (v 1), sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

private theorem swap_tensor_smooth
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor (n := 4) (V := ASDAdjoint.Fiber E) (p := 2)
        ASDAdjoint.AdjointModel
        (fun (q : ASDGeometry.Complement G) =>
          (alternateForm (X := TangentSpace (𝓡 4) q) (V := ASDAdjoint.Fiber E q) (T q)).toContinuousMultilinearMap) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT a β
  let c := extChartAt (𝓡 4) a
  let E₀ := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let U := c.target ∩ c.symm ⁻¹' E₀.baseSet
  let f (β : Fin 2 → Fin 4) (z : Model 4) := (E₀ ⟨c.symm z,
    T (c.symm z) (fun j => chartFrame a z (β j))⟩).2
  have hs : ContDiffOn ℝ ∞ (fun z => (1/2 : ℝ) • (f β z - f (β ∘ pairSwap) z)) U :=
    ((hT a β).sub (hT a (β ∘ pairSwap))).const_smul (1/2 : ℝ)
  apply hs.congr
  intro z hz
  let L := E₀.continuousLinearMapAt ℝ (c.symm z)
  have hL (v : ASDAdjoint.Fiber E (c.symm z)) : L v = (E₀ ⟨c.symm z,v⟩).2 :=
    E₀.continuousLinearMapAt_apply_of_mem ℝ hz.2 v
  have hf (d : Fin 2 → Fin 4) : f d z = L (T (c.symm z) (fun j => chartFrame a z (d j))) :=
    (hL _).symm
  rw [hf, hf]
  change (E₀ ⟨c.symm z, alternateTensorCLM (T (c.symm z)) (fun j => chartFrame a z (β j))⟩).2 = _
  rw [← hL]
  rw [alternateTensor_value, map_smul, map_sub]
  rfl

private theorem alternate_tensor_orbifold
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ} (L : ASDAdjoint.OrbifoldAtlas E ν omega)
    (T : ASDAdjoint.CovariantTensor E 2) (hT : ASDAdjoint.OrbifoldSmoothTensor E L 2 T) :
    ASDAdjoint.OrbifoldSmoothTensor E L 2 (fun (q : ASDGeometry.Complement G) =>
      (alternateForm (X := TangentSpace (𝓡 4) q) (V := ASDAdjoint.Fiber E q) (T q)).toContinuousMultilinearMap) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro s
  obtain ⟨f,hf,hRead,hDeck⟩ := hT s
  refine ⟨fun z => alternateTensorCLM (f z),
    (alternateTensorCLM (X := Model 4) (V := ASDAdjoint.AdjointModel)).contDiff.comp_contDiffOn hf, ?_, ?_⟩
  · intro z v
    change alternateTensorCLM (f z.val) v = (L.charts s).fiberIsometry z
      (alternateTensorCLM (T (ASDAdjoint.coverPoint ν (L.charts s).chart z))
        (fun i => ASDAdjoint.coverTangent ν (L.charts s).chart z (v i)))
    rw [alternateTensor_value, alternateTensor_value, map_smul, map_sub, hRead, hRead]
    rfl
  · intro k z hz v
    change alternateTensorCLM _ _ = _
    simp only [alternateTensor_value, map_smul, map_sub]
    rw [hDeck k z hz v]
    rw [show (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) ∘ pairSwap =
      (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z ((v ∘ pairSwap) i)) from rfl,
      hDeck k z hz (v ∘ pairSwap)]

end ActualAlternation

set_option linter.style.haveILetI false in
private theorem original_weak_selfdual_readout
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G),
      let T : ASDAdjoint.CovariantTensor E 2 := fun x => (F x).toContinuousMultilinearMap
      let V : ASDAdjoint.CovariantTensor E 2 :=
        fun x => (ASDClosedGraph.selfDualPart E g F x).toContinuousMultilinearMap
      let read (W : ASDAdjoint.CovariantTensor E 2) :=
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
          (fun _ => 1) W q
      read V =
        projectedRead (metricOrientationSign G q) 0 ASDDomains.coefficientDimension (read T) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g F q T V read
  let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
  have hZero (W : ASDAdjoint.CovariantTensor E 2) : read W = R (W q) := by
    unfold R
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    simp only [read, CovariantWeakSobolev.weightedTensor, one_mul]
  have hF : hodgeProjectionAt g q (T q) = V q := by
    rw [hodgeProjectionAt_value]
    change ((1/2 : ℝ) • (alternateForm (F q).toContinuousMultilinearMap +
      ASDGeometry.hodgeAt G g q (alternateForm (F q).toContinuousMultilinearMap))).toContinuousMultilinearMap =
        V q
    rw [alternateForm_of_alternating]
    rfl
  rw [hZero, hZero]
  apply (WithLp.equiv _ _).injective
  funext z
  obtain ⟨w,i,j,hw⟩ := prependToPair_surj 0 z.1
  let l := z.2
  have hz : z = (prependToPair 0 w i j, l) := Prod.ext hw rfl
  rw [hz]
  change (R (V q)).ofLp (prependToPair 0 w i j,l) =
    (projectedRead (metricOrientationSign G q) 0 ASDDomains.coefficientDimension (R (T q))).ofLp
      (prependToPair 0 w i j,l)
  rw [projectedRead_row]
  have h := fiberTailProjection_CFC_rows E J g q 0 (T q) w i j l
  change (R (hodgeProjectionAt g q (T q))).ofLp (prependToPair 0 w i j,l) = _ at h
  rw [hF] at h
  exact h

set_option linter.style.haveILetI false in
private theorem original_measured_projected_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions) :
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let m := S.order - 2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let ad := ASDAdjoint.AdjointModel
  let Tan := TangentSpace (𝓡 4) (M := P)
  let W := ASDAdjoint.Fiber E
  (∀ a : P, @Measurable P (ad →L[ℝ] ad) (borel P) (borel _)
      (fun q => ((trivializationAt ad W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad W a).symmL ℝ q))) →
  (∀ a : P, @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ (hMeas : AEMeasurable (metricOrientationSign G) μ),
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D 2 m
    let mapCore := ASDDomains.jetMap E J S.atlas g μ A D 2 m
    ∀ (a : Core), ∃ b : Core,
      projectProduct hMeas (metricOrientationSign_norm G) m ASDDomains.coefficientDimension
        (mapCore a) = mapCore b ∧
      b.val.val = (fun q => (ASDClosedGraph.selfDualPart E g
        (fun q' => alternateForm (a.val.val q')) q).toContinuousMultilinearMap) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let m := S.order - 2
  let r := ASDDomains.coefficientDimension
  let b₀ := ASDDomains.coefficientBasis
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hAd hTan hMeas a
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D 2 m
  let mapCore := ASDDomains.jetMap E J S.atlas g μ A D 2 m
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2
  let read (T : Tensor) (k : ℕ) :=
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b₀ (fun _ => 1) T k
  let asTensor (F : ASDClosedGraph.TwoForm E) : Tensor := fun q => (F q).toContinuousMultilinearMap
  let plus := ASDClosedGraph.selfDualPart E g
  let alt (T : Tensor) : ASDClosedGraph.TwoForm E := fun q => alternateForm (T q)
  let s := metricOrientationSign G
  let hS := metricOrientationSign_norm G
  change ∃ b : Core, projectProduct hMeas hS m r (mapCore a) = mapCore b ∧
    b.val.val = asTensor (plus (alt a.val.val))
  let T : Tensor := a.val.val
  let hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T := a.val.property.1
  let F := alt T
  let V := asTensor (plus F)
  have hAltSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (asTensor F) :=
    swap_tensor_smooth E J T hT
  have hAltOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 (asTensor F) :=
    alternate_tensor_orbifold E S.atlas T a.property
  have hPub :=
    OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hν hGeom F
  have hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V :=
    hPub.2.1 hAltSmooth
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 V := hPub.2.2 hAltOrb
  have hAltValue (q : P) (X Y : TangentSpace (𝓡 4) q) :
      F q ![X,Y] = (1/2 : ℝ) • (T q ![X,Y] - T q ![Y,X]) := by
    change alternateTensorCLM (T q) ![X,Y] = _
    rw [alternateTensor_value, swap_pair_value]
  have hRead (k : ℕ) (q : P) :
      read V k q = projectedRead (s q) k r (read T k q) := by
    apply (WithLp.equiv _ _).injective
    funext z
    obtain ⟨w,i,j,hw⟩ := prependToPair_surj k z.1
    let l := z.2
    have hz : z = (prependToPair k w i j,l) := Prod.ext hw rfl
    rw [hz]
    change (read V k q).ofLp (prependToPair k w i j,l) =
      (projectedRead (s q) k r (read T k q)).ofLp (prependToPair k w i j,l)
    rw [projectedRead_row]
    have h := OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout.the_same_original_covariant_jet_reads_the_actual_self_dual_projection
      S T F hT hAltValue hSmooth k q w i j l
    let t := (read T k q).ofLp
    let a (a b : Fin 4) := (1/2 : ℝ) *
      (t (literalAppendPair k w a b,l) - t (literalAppendPair k w b a,l))
    let d := dualOrderedPair (i,j)
    change (read V k q).ofLp (literalAppendPair k w i j,l) =
      (1/2 : ℝ) * (a i j + s q * a d.1 d.2) at h
    unfold a t at h
    simpa only [literalAppendPair_eq] using h
  have hFin (j : Fin (m+1)) : MemLp (read V j.val) 2 μ := by
    have hB :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAd hTan 2 V hSmooth
        (fun _ => 1) measurable_const j.val
    let C := CoeffJet j.val r
    letI : MeasurableSpace C := borel C
    letI : BorelSpace C := ⟨rfl⟩
    refine (a.val.property.2 j).mono hB.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun q => by
      change ‖read V j.val q‖ ≤ ‖read T j.val q‖
      rw [hRead]
      exact projectedRead_contracts (hS q) j.val r (read T j.val q)
  let b : Core := ⟨⟨V,hSmooth,hFin⟩,hOrb⟩
  refine ⟨b,?_ ,rfl⟩
  apply (WithLp.equiv _ _).injective
  funext j
  apply Lp.ext
  have hA : (fun q => (mapCore a).ofLp j q) =ᵐ[μ] read T j.val :=
    (a.val.property.2 j).coeFn_toLp
  have hB : (fun q => (mapCore b).ofLp j q) =ᵐ[μ] read V j.val := (hFin j).coeFn_toLp
  filter_upwards [projectProduct_ae hMeas hS m r (mapCore a) j,hA,hB] with q hp ha hb
  exact hp.trans ((congrArg (projectedRead (s q) j.val r) ha).trans ((hRead j.val q).symm.trans hb.symm))

private theorem restrictCoreProjection {Z C : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (jet : C → Z) (Y : Submodule ℝ Z) (hY : (Y : Set Z) = closure (Set.range jet))
    (P : Z →L[ℝ] Z) (hNorm : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hCore : ∀ a, ∃ b, P (jet a) = jet b) :
    ∃ proj : Y →L[ℝ] Y, ‖proj‖ ≤ 1 ∧ ∀ x : Y, (proj x).val = P x.val := by
  have hStable : Set.MapsTo P (closure (Set.range jet)) (closure (Set.range jet)) := by
    apply closure_minimal _ (isClosed_closure.preimage P.continuous)
    rintro x ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := hCore a
    change P (jet a) ∈ closure (Set.range jet)
    rw [hb]
    exact subset_closure (Set.mem_range_self b)
  let proj : Y →L[ℝ] Y :=
    (P.comp Y.subtypeL).codRestrict Y (fun x => by
      change P x.val ∈ (Y : Set Z)
      rw [hY]
      apply hStable
      rw [← hY]
      exact x.property)
  refine ⟨proj, ?_, fun _ => rfl⟩
  apply proj.opNorm_le_bound (by norm_num)
  intro x
  change ‖P x.val‖ ≤ 1 * ‖x.val‖
  rw [one_mul]
  exact hNorm x.val

private theorem projectProduct_preserves_readout {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {s : P → ℝ}
    (hs : AEMeasurable s μ) (hb : ∀ q, ‖s q‖ ≤ 1) (m r : ℕ)
    (x : CoeffProduct μ m r) (f g : P → CoeffJet 0 r)
    (hf : f =ᵐ[μ] (fun q => x.ofLp 0 q))
    (hg : ∀ q, g q = projectedRead (s q) 0 r (f q)) :
    g =ᵐ[μ] (fun q => (projectProduct hs hb m r x).ofLp 0 q) := by
  filter_upwards [hf, projectProduct_ae hs hb m r x 0] with q hq hp
  rw [hg q, hq]
  exact hp.symm

set_option linter.style.haveILetI false in
theorem the_same_original_selfdual_projection_is_bounded_and_reads_the_actual_curvature :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  0 < ν → S.GeometryConditions →
  let W := ASDAdjoint.Fiber E;
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := P);
  let FiberMap := ad →L[ℝ] ad;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  let m := S.order;
  let TForm := ASDClosedGraph.TwoForm E;
  let asTensor := fun (F : TForm) (q : P) => (F q).toContinuousMultilinearMap;
  let plus := fun (F : TForm) => ASDClosedGraph.selfDualPart E g F;
  let Jet := ASDDomains.JetSpace μ 2 (m-2);
  let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 2 (m-2);
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 2 (m-2);
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 (m-2);
  ∀ (Y : Submodule ℝ Jet) (hY : (Y : Set Jet) = Native),
    let enc (x : Y) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 2 (m-2) :=
      ⟨x.val, by
        change x.val ∈ Native
        rw [← hY]
        exact x.property⟩;
    let Phys := fun (x : Y) (F : TForm) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 2 (m-2) (fun _ => 1)
        (enc x) (asTensor F);
    ∃ proj : Y →L[ℝ] Y,
      ‖proj‖ ≤ 1 ∧
      (∀ (x : Y) (a : Core) (F : TForm), x.val = coreJet a →
        a.val.val = asTensor F →
        ∃ b : Core, (proj x).val = coreJet b ∧ b.val.val = asTensor (plus F)) ∧
      ∀ (x : Y) (F : TForm), Phys x F → Phys (proj x) (plus F) := by
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let A := S.reference.val.val
  let μ := S.measure
  let m := S.order - 2
  let r := ASDDomains.coefficientDimension
  let b₀ := ASDDomains.coefficientBasis
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hν hGeom hBorel Y hY
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D 2 m
  let Native := ASDDomains.SobolevJetSet E J S.atlas g μ A D 2 m
  change (Y : Set (ASDDomains.JetSpace μ 2 m)) = Native at hY
  let mapCore := ASDDomains.jetMap E J S.atlas g μ A D 2 m
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2
  let asTensor (F : ASDClosedGraph.TwoForm E) : Tensor := fun q => (F q).toContinuousMultilinearMap
  let plus := ASDClosedGraph.selfDualPart E g
  let alt (T : Tensor) : ASDClosedGraph.TwoForm E := fun q => alternateForm (T q)
  have hMeas := (metricOrientationSign_measurable G (fun a => (hBorel a).2.2.2)).aemeasurable (μ := μ)
  let s := metricOrientationSign G
  let hS := metricOrientationSign_norm G
  let P₀ := projectProduct hMeas hS m r
  have hCore (a : Core) :
      ∃ b : Core, P₀ (mapCore a) = mapCore b ∧ b.val.val = asTensor (plus (alt a.val.val)) :=
    original_measured_projected_core S hν hGeom (fun a => (hBorel a).1)
      (fun a => (hBorel a).2.2.2) hMeas a
  have hY' : (Y : Set (ASDDomains.JetSpace μ 2 m)) = closure (Set.range mapCore) := hY
  obtain ⟨proj,hNorm,hVal⟩ := restrictCoreProjection mapCore Y hY' P₀
    (fun z => projectProductLinear_norm hMeas hS m r z)
    (fun a => by
      obtain ⟨b,hb,_⟩ := hCore a
      exact ⟨b,hb⟩)
  refine ⟨proj, hNorm, ?_, ?_⟩
  · intro x a F hx hF
    obtain ⟨b,hb,hbF⟩ := hCore a
    refine ⟨b,?_,?_⟩
    · change (proj x).val = mapCore b
      change x.val = mapCore a at hx
      rw [hVal x,hx,hb]
    · change a.val.val = asTensor F at hF
      have hAlt : alt a.val.val = F := by
        rw [hF]
        funext q
        exact alternateForm_of_alternating (F q)
      rw [hbF,hAlt]
  · intro x F hPhys
    let atZero (T : Tensor) :=
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b₀ (fun _ => 1) T
    have hPhys' : atZero (asTensor F) =ᵐ[μ] (fun q => x.val.ofLp 0 q) := by
      simpa only [ASDDomains.PhysicalRealization, ASDDomains.zeroJet, one_smul] using hPhys
    have hPlus (q : P) :
        atZero (asTensor (plus F)) q = projectedRead (s q) 0 r (atZero (asTensor F) q) := by
      exact original_weak_selfdual_readout E J g F q
    have hOutput := projectProduct_preserves_readout hMeas hS m r x.val
      (atZero (asTensor F)) (atZero (asTensor (plus F))) hPhys' hPlus
    simp only [ASDDomains.PhysicalRealization,ASDDomains.zeroJet,one_smul]
    change atZero (asTensor (plus F)) =ᵐ[μ] (fun q => (proj x).val.ofLp 0 q)
    rw [hVal x]
    exact hOutput

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
