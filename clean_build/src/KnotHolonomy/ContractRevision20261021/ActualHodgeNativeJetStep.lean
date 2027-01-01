import KnotHolonomy.ContractRevision20261021.ActualNativeJetSlotAlgebra
import KnotHolonomy.ContractRevision20261021.ActualHodgeNativeFirstDerivative

/-!
SOURCE ONLY. One literal native-derivative step for two actual tensors of
rank tensorRank 2 j. The hypotheses describing their previous-order pair
coefficients are an induction interface, not new Raw or solution inputs.
The intended application uses exactly the two recursively determined
families nativeSmoothTensorJet(F) and nativeSmoothTensorJet(hodgeAt F).

The actual LC sum is split into the leading derivative slots and the last
two original slots. The former and the same fiber connection commute with
the finite Hodge coefficient sum. The latter cancel against the already
derived dQ = RQ - QR. No selected chart is differentiated and no Hodge
parallelness, norm equality, MemLp, core or completed map is assumed.
This step alone does not discharge the all-order induction interface.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeNativeJetStep
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualNativeJetSlotAlgebra ActualHodgeCoefficientAlgebra
open ActualHodgeCoefficientDerivative ActualHodgeCovariantCoefficient

/-- The original six-pair connection formula only needs the alternating
values of the same two slots. The pair 31 retains its original sign. -/
theorem pairConnectionMatrix_apply_skew
    (C : Matrix (Fin 4) (Fin 4) ℝ) (f : Fin 4 → Fin 4 → ℝ)
    (hf : ∀ i j, f i j = -f j i) (k : Fin 6) :
    (∑ l : Fin 6, pairConnectionMatrix C k l *
      f (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)) =
      (∑ i : Fin 4, C i (ASDGeometry.pairFirst k) *
        f i (ASDGeometry.pairSecond k)) +
      ∑ i : Fin 4, C i (ASDGeometry.pairSecond k) *
        f (ASDGeometry.pairFirst k) i := by
  have hdiag (i : Fin 4) : f i i = 0 := by
    have h := hf i i
    linarith
  have h10 := hf 1 0
  have h20 := hf 2 0
  have h30 := hf 3 0
  have h32 := hf 3 2
  have h13 := hf 1 3
  have h21 := hf 2 1
  fin_cases k <;>
    simp [pairConnectionMatrix, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
      Fin.sum_univ_succ, hdiag, h10, h20, h30, h32, h13, h21] <;> ring

/-- Only the two original slots are collected into the six-pair matrix.
Every leading derivative slot is held fixed in this identity. -/
theorem nativeJetConcat_tailPairSlotSum
    (C : Matrix (Fin 4) (Fin 4) ℝ) (j : ℕ)
    (f : (Fin (tensorRank 2 j) → Fin 4) → ℝ)
    (leading : Fin j → Fin 4)
    (hf : ∀ i l : Fin 4,
      f (nativeJetConcat 2 j leading ![i,l]) =
        -f (nativeJetConcat 2 j leading ![l,i])) (k : Fin 6) :
    (∑ slot : Fin 2, ∑ v : Fin 4,
      C v (![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k] slot) *
        f (nativeJetConcat 2 j leading
          (Function.update ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k] slot v))) =
      ∑ l : Fin 6, pairConnectionMatrix C k l *
        f (nativeJetConcat 2 j leading
          ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l]) := by
  have h0 (v : Fin 4) :
      Function.update ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k] 0 v =
        ![v,ASDGeometry.pairSecond k] := by
    funext i
    fin_cases i <;> simp
  have h1 (v : Fin 4) :
      Function.update ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k] 1 v =
        ![ASDGeometry.pairFirst k,v] := by
    funext i
    fin_cases i <;> simp
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
    using (pairConnectionMatrix_apply_skew C
      (fun i l => f (nativeJetConcat 2 j leading ![i,l])) hf k).symm

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- A previous-order relation on one genuine open chart propagates through
the SAME actual native derivative. All geometric connections and all slots
are literal original definitions. The later induction must supply the two
alternating-slot identities and discharge the previous-order relation. -/
theorem actualHodge_nativeTensor_coefficient_step (j : ℕ)
    (T U : ASDAdjoint.CovariantTensor E (tensorRank 2 j))
    (a : ASDGeometry.Complement G) (z : Model 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hT : SmoothTensor ASDAdjoint.AdjointModel T)
      (hU : SmoothTensor ASDAdjoint.AdjointModel U)
      (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a),
    (∀ (leading : Fin j → Fin 4) (i l : Fin 4) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b T a
          (nativeJetConcat 2 j leading ![i,l]) out z =
        -tensorCoefficient ASDAdjoint.AdjointModel b T a
          (nativeJetConcat 2 j leading ![l,i]) out z) →
    (∀ (leading : Fin j → Fin 4) (i l : Fin 4) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b U a
          (nativeJetConcat 2 j leading ![i,l]) out z =
        -tensorCoefficient ASDAdjoint.AdjointModel b U a
          (nativeJetConcat 2 j leading ![l,i]) out z) →
    (∀ (w : Model 4), w ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a →
      ∀ (leading : Fin j → Fin 4) (k : Fin 6) (out : Fin r),
        tensorCoefficient ASDAdjoint.AdjointModel b U a
            (nativeJetConcat 2 j leading
              ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k]) out w =
          ∑ l : Fin 6, nativeChartHodgeCoefficient G g a w k l *
            tensorCoefficient ASDAdjoint.AdjointModel b T a
              (nativeJetConcat 2 j leading
                ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l]) out w) →
    ∀ (direction : Fin 4) (leading : Fin j → Fin 4) (k : Fin 6) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b
          (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val U hU) a
          (Fin.cases direction (nativeJetConcat 2 j leading
            ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k])) out z =
        ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l *
          tensorCoefficient ASDAdjoint.AdjointModel b
            (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT) a
            (Fin.cases direction (nativeJetConcat 2 j leading
              ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l])) out z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hT hU hz hantiT hantiU hrelation direction leading k out
  let f : (Fin j → Fin 4) → Fin r → Fin 6 → Model 4 → ℝ := fun index input l =>
    tensorCoefficient ASDAdjoint.AdjointModel b T a
      (nativeJetConcat 2 j index ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l]) input
  let u : (Fin j → Fin 4) → Fin r → Fin 6 → Model 4 → ℝ := fun index input l =>
    tensorCoefficient ASDAdjoint.AdjointModel b U a
      (nativeJetConcat 2 j index ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l]) input
  let Q : Model 4 → Matrix (Fin 6) (Fin 6) ℝ := nativeChartHodgeCoefficient G g a
  let C : Matrix (Fin 4) (Fin 4) ℝ := fun i l => christoffel g a z i direction l
  let R : Matrix (Fin 6) (Fin 6) ℝ := pairConnectionMatrix C
  let B : Fin r → ℝ := fun input =>
    connectionCoefficient ASDAdjoint.AdjointModel Dref.val b a direction out input z
  let v : Model 4 := EuclideanSpace.basisFun (Fin 4) ℝ direction
  have hf (index : Fin j → Fin 4) (input : Fin r) (l : Fin 6) :
      DifferentiableAt ℝ (f index input l) z :=
    ((nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel b T hT a
      (nativeJetConcat 2 j index ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l])
      input).contDiffAt ((nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a).mem_nhds hz)).differentiableAt (by simp)
  have hstar (index : Fin j → Fin 4) (input : Fin r) (l : Fin 6)
      (w : Model 4) (hw : w ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) :
      u index input l w = ∑ s : Fin 6, Q w l s * f index input s w :=
    hrelation w hw index l input
  have hdstar : fderiv ℝ (u leading out k) z =
      fderiv ℝ (fun w => ∑ l : Fin 6, Q w k l * f leading out l w) z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) a).mem_nhds hz] with w hw
    exact hstar leading out k w hw
  have hinput (l : Fin 6) :
      tensorCoefficient ASDAdjoint.AdjointModel b
          (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT) a
          (Fin.cases direction (nativeJetConcat 2 j leading
            ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l])) out z =
        fderiv ℝ (f leading out l) z v +
          (∑ input : Fin r, B input * f leading input l z) -
          ((∑ slot : Fin j, ∑ t : Fin 4,
            C t (leading slot) * f (Function.update leading slot t) out l z) +
            ∑ s : Fin 6, R l s * f leading out s z) := by
    rw [nativeCovariantTensor_coefficient_formula ASDAdjoint.AdjointModel b g Dref.val
      T hT a z hz direction
      (nativeJetConcat 2 j leading ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l]) out]
    rw [nativeJetConcat_slotSum C j
      (fun index => tensorCoefficient ASDAdjoint.AdjointModel b T a index out z)]
    rw [nativeJetConcat_tailPairSlotSum C j
      (fun index => tensorCoefficient ASDAdjoint.AdjointModel b T a index out z)
      leading (fun i t => hantiT leading i t out) l]
  have houtput :
      tensorCoefficient ASDAdjoint.AdjointModel b
          (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val U hU) a
          (Fin.cases direction (nativeJetConcat 2 j leading
            ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k])) out z =
        fderiv ℝ (u leading out k) z v +
          (∑ input : Fin r, B input * u leading input k z) -
          ((∑ slot : Fin j, ∑ t : Fin 4,
            C t (leading slot) * u (Function.update leading slot t) out k z) +
            ∑ s : Fin 6, R k s * u leading out s z) := by
    rw [nativeCovariantTensor_coefficient_formula ASDAdjoint.AdjointModel b g Dref.val
      U hU a z hz direction
      (nativeJetConcat 2 j leading ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k]) out]
    rw [nativeJetConcat_slotSum C j
      (fun index => tensorCoefficient ASDAdjoint.AdjointModel b U a index out z)]
    rw [nativeJetConcat_tailPairSlotSum C j
      (fun index => tensorCoefficient ASDAdjoint.AdjointModel b U a index out z)
      leading (fun i t => hantiU leading i t out) k]
  have hbase :
      fderiv ℝ (fun w => ∑ l : Fin 6, Q w k l * f leading out l w) z v -
          (∑ s : Fin 6, R k s * (∑ l : Fin 6, Q z s l * f leading out l z)) =
        ∑ l : Fin 6, Q z k l *
          (fderiv ℝ (f leading out l) z v - ∑ s : Fin 6, R l s * f leading out s z) := by
    simpa only [LinearMap.zero_apply, add_zero, smul_eq_mul,
      actualChartTwoFormConnectionCoefficient, R, C] using
      actualHodgeCoefficient_covariantDerivative G g a z hz.1 direction
        (f leading out) (hf leading out) (0 : ℝ →ₗ[ℝ] ℝ) k
  have hconnection :
      (∑ input : Fin r, B input * (∑ l : Fin 6, Q z k l * f leading input l z)) =
        ∑ l : Fin 6, Q z k l * (∑ input : Fin r, B input * f leading input l z) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro input _
    ring
  have hleading :
      (∑ slot : Fin j, ∑ t : Fin 4,
        C t (leading slot) *
          (∑ l : Fin 6, Q z k l * f (Function.update leading slot t) out l z)) =
        ∑ l : Fin 6, Q z k l *
          (∑ slot : Fin j, ∑ t : Fin 4,
            C t (leading slot) * f (Function.update leading slot t) out l z) := by
    simp only [Finset.mul_sum]
    calc
      _ = ∑ slot : Fin j, ∑ l : Fin 6, ∑ t : Fin 4,
          C t (leading slot) *
            (Q z k l * f (Function.update leading slot t) out l z) := by
        apply Finset.sum_congr rfl
        intro slot _
        rw [Finset.sum_comm]
      _ = ∑ l : Fin 6, ∑ slot : Fin j, ∑ t : Fin 4,
          C t (leading slot) *
            (Q z k l * f (Function.update leading slot t) out l z) := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro slot _
        apply Finset.sum_congr rfl
        intro t _
        ring
  rw [houtput, hdstar]
  simp_rw [hstar _ _ _ z hz, hinput]
  calc
    _ = (fderiv ℝ (fun w => ∑ l : Fin 6, Q w k l * f leading out l w) z v -
        (∑ s : Fin 6, R k s * (∑ l : Fin 6, Q z s l * f leading out l z))) +
        (∑ input : Fin r, B input * (∑ l : Fin 6, Q z k l * f leading input l z)) -
        (∑ slot : Fin j, ∑ t : Fin 4, C t (leading slot) *
          (∑ l : Fin 6, Q z k l * f (Function.update leading slot t) out l z)) := by ring
    _ = (∑ l : Fin 6, Q z k l *
        (fderiv ℝ (f leading out l) z v - ∑ s : Fin 6, R l s * f leading out s z)) +
        (∑ l : Fin 6, Q z k l * (∑ input : Fin r, B input * f leading input l z)) -
        (∑ l : Fin 6, Q z k l * (∑ slot : Fin j, ∑ t : Fin 4,
          C t (leading slot) * f (Function.update leading slot t) out l z)) := by
      rw [hbase, hconnection, hleading]
    _ = _ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring

#print axioms pairConnectionMatrix_apply_skew
#print axioms nativeJetConcat_tailPairSlotSum
#print axioms actualHodge_nativeTensor_coefficient_step
end KnotHolonomy.ContractRevision20261021.ActualHodgeNativeJetStep
