import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

noncomputable section

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDParallelEndSectionPreservesAllActualJets

universe u


open Filter KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

open private originalEndMultiplication originalSmoothEnd_product originalNativeEndCovariantDerivative_product from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 650000

/-- Parallelism and commutation on an open set propagate along every ordered
jet of the same native End connection. -/

theorem the_same_parallel_end_section_commutes_with_all_actual_covariant_jets :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P := ASDGeometry.Complement G
      let E := S.bundle
      let H := S.endGeometry
      let M := ASDWeightedGauge.EndModel
      let V := ASDWeightedGauge.EndFiber E
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := H.fiberBundle
      letI := H.vectorBundle
      letI := H.smoothBundle
      ∀ (U : Set P), IsOpen U →
        ∀ (T Z : CovariantSobolev.Tensor (n := 4) (V := V) 0),
          CovariantSobolev.SmoothTensor M T → CovariantSobolev.SmoothTensor M Z →
          let jet (A : CovariantSobolev.Tensor (n := 4) (V := V) 0) (n : ℕ) (q : P) :=
            CovariantSobolev.jetAt M S.metricData.metric S.nativeEnd.val A n q
          let op (q : P) := ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q)
          (∀ (q : P), q ∈ U → ∀ v, jet Z 1 q v = 0) →
          (∀ (q : P), q ∈ U →
            (op q (Z q 0)).comp (op q (T q 0)) =
              (op q (T q 0)).comp (op q (Z q 0))) →
          (∀ (n : ℕ) (q : P), q ∈ U → ∀ v, jet Z (n + 1) q v = 0) ∧
          ∀ (n : ℕ) (q : P), q ∈ U → ∀ v,
            (op q (Z q 0)).comp (op q (jet T n q v)) =
              (op q (jet T n q v)).comp (op q (Z q 0)) := by
  classical
  intro K disk ν omega S G P E H M V
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro U hU T Z hT hZ jet op hFirstZ hZT
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Field := CovariantSobolev.VectorField (n := 4) (M := P)
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let SmoothField (Y : Field) : Prop :=
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (𝓡 4) P))
  let Section := ASDWeightedGauge.EndSection E
  let SmoothSection := ASDWeightedGauge.SmoothEndSection E H
  let eval {k : ℕ} (B : Tensor k) (Y : Fin k → Field) : Section :=
    fun q => B q (fun i => Y i q)
  let tail {k : ℕ} (X : Fin (k + 1) → Field) : Fin k → Field := fun i => X i.succ
  let correction {k : ℕ} (B : Tensor k) (X : Fin (k + 1) → Field) (q : P) : V q :=
    ∑ i : Fin k, eval B (Function.update (tail X) i
      (CovariantSobolev.leviCivitaFormula g (tail X i) (X 0))) q
  let jetTensor (B : Tensor 0) (hB : CovariantSobolev.SmoothTensor M B) (n : ℕ) :=
    EndHigherCovariantJets.smoothEndJetTensor E H g A D B hB n
  have jetSmooth (B : Tensor 0) (hB : CovariantSobolev.SmoothTensor M B) (n : ℕ) :
      CovariantSobolev.SmoothTensor M (jetTensor B hB n) :=
    EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D B hB n
  have jetValue (B : Tensor 0) (hB : CovariantSobolev.SmoothTensor M B)
      (n : ℕ) (q : P) (v : Fin (CovariantSobolev.tensorRank 0 n) → Tan q) :
      jetTensor B hB n q v = jet B n q v :=
    congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D B hB n q) v
  have jetStep (B : Tensor 0) (hB : CovariantSobolev.SmoothTensor M B) (n : ℕ) (q : P) :
      jetTensor B hB (n + 1) q =
        EndHigherCovariantJets.endFirstTensor E H g D.val (jetTensor B hB n) (jetSmooth B hB n) q :=
    congrFun (EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D B hB n) q
  have fieldsThrough (k : ℕ) (q : P) (v : Fin k → Tan q) :
      ∃ X : Fin k → Field, (∀ i, SmoothField (X i)) ∧ (fun i => X i q) = v := by
    choose X hX hXq using fun i => original_global_smooth_vector_field_with_value q (v i)
    exact ⟨X, hX, funext hXq⟩
  have smoothEval {k : ℕ} (B : Tensor k) (hB : CovariantSobolev.SmoothTensor M B)
      (Y : Fin k → Field) (hY : ∀ i, SmoothField (Y i)) : SmoothSection (eval B Y) := by
    exact contMDiffOn_univ.mp (EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H B hB
      Set.univ isOpen_univ Y (fun i => (hY i).contMDiffOn))
  have firstFormula {k : ℕ} (B : Tensor k) (hB : CovariantSobolev.SmoothTensor M B)
      (q : P) (X : Fin (k + 1) → Field) (hX : ∀ i, SmoothField (X i)) :
      EndHigherCovariantJets.endFirstTensor E H g D.val B hB q (fun i => X i q) =
        D.val (eval B (tail X)) q (X 0 q) - correction B X q :=
    (EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g D.val B hB q X
      (fun i => ((hX i) q).mdifferentiableAt (by simp))).symm
  have covCongr (σ τ : Section) (hσ : SmoothSection σ) (hτ : SmoothSection τ)
      (q : P) (hEq : ∀ᶠ x in 𝓝 q, σ x = τ x) :
      D.val σ q = D.val τ q :=
    D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hσ q).mdifferentiableAt (by simp)) ((hτ q).mdifferentiableAt (by simp))
      (Filter.univ_mem : (Set.univ : Set P) ∈ 𝓝 q) hEq
  have zeroSmooth : SmoothSection 0 := by
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, M)) ∞ (Bundle.zeroSection M V)
    exact Bundle.contMDiff_zeroSection ℝ V
  have positiveZ : ∀ (n : ℕ) (q : P), q ∈ U →
      ∀ v, jetTensor Z hZ (n + 1) q v = 0 := by
    intro n
    induction n with
    | zero =>
      intro q hq v
      exact (jetValue Z hZ 1 q v).trans (hFirstZ q hq v)
    | succ n ih =>
      intro q hq v
      obtain ⟨X, hX, hXq⟩ := fieldsThrough (CovariantSobolev.tensorRank 0 (n + 1) + 1) q v
      let B := jetTensor Z hZ (n + 1)
      let σ := eval B (tail X)
      have hσ := smoothEval B (jetSmooth Z hZ (n + 1)) (tail X) (fun i => hX i.succ)
      have hGerm : ∀ᶠ x in 𝓝 q, σ x = (0 : Section) x := by
        filter_upwards [hU.mem_nhds hq] with x hx
        exact ih x hx _
      have hCov : D.val σ q = 0 :=
        (covCongr σ 0 hσ zeroSmooth q hGerm).trans (congrFun D.val.zero q)
      have hCorr : correction B X q = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact ih q hq _
      rw [← hXq, jetStep Z hZ (n + 1) q]
      refine (firstFormula (jetTensor Z hZ (n + 1)) (jetSmooth Z hZ (n + 1)) q X hX).trans ?_
      change D.val σ q (X 0 q) - correction B X q = 0
      simp only [hCov, hCorr, zero_apply, sub_zero]
  let Z₀ : Section := fun q => Z q 0
  have evalZ₀ (Y : Fin 0 → Field) : eval Z Y = Z₀ := by
    funext q
    exact congrArg (Z q) (Subsingleton.elim _ _)
  have smoothZ₀ : SmoothSection Z₀ := by
    let Y : Fin 0 → Field := Fin.elim0
    exact evalZ₀ Y ▸ smoothEval Z hZ Y (fun i => Fin.elim0 i)
  have parallelZ₀ (q : P) (hq : q ∈ U) (w : Tan q) : D.val Z₀ q w = 0 := by
    obtain ⟨X, hX, hXq⟩ := fieldsThrough 1 q (fun _ => w)
    have h := firstFormula Z hZ q X hX
    have hCorr : correction Z X q = 0 := by
      simp [correction]
    rw [evalZ₀ (tail X), hCorr, sub_zero,
      show X 0 q = w from congrFun hXq (0 : Fin 1)] at h
    have hRead := congrFun (EndHigherCovariantJets.endFirstTensor_full_value E H g D.val Z hZ q)
      (fun i => X i q)
    exact h.symm.trans (hRead.trans (hFirstZ q hq _))
  let comm (q : P) : V q →L[ℝ] V q :=
    (originalEndMultiplication (E.Fiber q) (Z₀ q)) -
      ((originalEndMultiplication (E.Fiber q)).flip (Z₀ q))
  have commZero (q : P) (b : V q) :
      comm q b = 0 ↔
        (op q (Z₀ q)).comp (op q b) = (op q b).comp (op q (Z₀ q)) := by
    change (op q (Z₀ q)).comp (op q b) - (op q b).comp (op q (Z₀ q)) = 0 ↔ _
    exact sub_eq_zero
  have covariantCommutes (σ : Section) (hσ : SmoothSection σ)
      (hComm : ∀ x ∈ U, comm x (σ x) = 0) (q : P) (hq : q ∈ U) (w : Tan q) :
      comm q (D.val σ q w) = 0 := by
    let left : Section := fun x => (op x (Z₀ x)).comp (op x (σ x))
    let right : Section := fun x => (op x (σ x)).comp (op x (Z₀ x))
    have hLeft : SmoothSection left := originalSmoothEnd_product S Z₀ σ smoothZ₀ hσ
    have hRight : SmoothSection right := originalSmoothEnd_product S σ Z₀ hσ smoothZ₀
    have hGerm : ∀ᶠ x in 𝓝 q, left x = right x := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact (commZero x (σ x)).mp (hComm x hx)
    have hCov : op q (D.val left q w) = op q (D.val right q w) :=
      congrArg (fun L : Tan q →L[ℝ] V q => op q (L w)) (covCongr left right hLeft hRight q hGerm)
    have hL := originalNativeEndCovariantDerivative_product S Z₀ σ smoothZ₀ hσ hLeft q w
    have hR := originalNativeEndCovariantDerivative_product S σ Z₀ hσ smoothZ₀ hRight q w
    change op q (D.val left q w) =
      (op q (D.val Z₀ q w)).comp (op q (σ q)) +
        (op q (Z₀ q)).comp (op q (D.val σ q w)) at hL
    change op q (D.val right q w) =
      (op q (D.val σ q w)).comp (op q (Z₀ q)) +
        (op q (σ q)).comp (op q (D.val Z₀ q w)) at hR
    rw [hL, hR, parallelZ₀ q hq w] at hCov
    exact (commZero q _).mpr (by
      simpa only [show op q (0 : V q) = 0 from rfl, ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.comp_zero, zero_add, add_zero] using hCov)
  have allComm : ∀ (n : ℕ) (q : P), q ∈ U →
      ∀ v, comm q (jetTensor T hT n q v) = 0 := by
    intro n
    induction n with
    | zero =>
      intro q hq v
      change Fin 0 → Tan q at v
      have hv : v = 0 := Subsingleton.elim _ _
      rw [hv]
      exact (commZero q _).mpr (hZT q hq)
    | succ n ih =>
      intro q hq v
      obtain ⟨X, hX, hXq⟩ := fieldsThrough (CovariantSobolev.tensorRank 0 n + 1) q v
      let B := jetTensor T hT n
      let σ := eval B (tail X)
      have hσ := smoothEval B (jetSmooth T hT n) (tail X) (fun i => hX i.succ)
      have hDeriv : comm q (D.val σ q (X 0 q)) = 0 :=
        covariantCommutes σ hσ (fun x hx => ih x hx _) q hq (X 0 q)
      have hCorr : comm q (correction B X q) = 0 := by
        unfold correction
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro i _
        exact ih q hq _
      rw [← hXq, jetStep T hT n q]
      refine (congrArg (comm q) (firstFormula (jetTensor T hT n) (jetSmooth T hT n) q X hX)).trans ?_
      change comm q (D.val σ q (X 0 q) - correction B X q) = 0
      rw [map_sub, hDeriv, hCorr, sub_zero]
  refine ⟨fun n q hq v => (jetValue Z hZ (n + 1) q v).symm.trans (positiveZ n q hq v), ?_⟩
  intro n q hq v
  have h := allComm n q hq v
  rw [jetValue T hT n q v] at h
  exact (commZero q _).mp h

#print axioms the_same_parallel_end_section_commutes_with_all_actual_covariant_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDParallelEndSectionPreservesAllActualJets
