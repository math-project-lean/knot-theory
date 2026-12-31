import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordCovariance
import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence
import KnotHolonomy.ProofExecution20261113.S4DiracGreenFlux

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

private def b644Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B644:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_eb01ad6c9a9a_B644_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B644" then
    IO.FS.withFile "B644_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b644Boundary "BEGIN"




namespace KnotHolonomy.ProofExecution20261113.S4NativeDiracRadialCliffordAnticommutator
universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5

section CliffordSum

variable {T P M : Type*}
  [AddCommGroup T] [Module ℝ T] [AddCommGroup P] [Module ℝ P] [AddCommGroup M] [Module ℝ M]

private def linearOfAddSmul (f : T → M)
    (h : ∀ v w (r : ℝ), f (v + r • w) = f v + r • f w) : T →ₗ[ℝ] M where
  toFun := f
  map_add' v w := by simpa only [one_smul] using h v w 1
  map_smul' r v := by
    have h0 : f 0 = 0 := by
      have hz : f 0 + 0 = f 0 + f 0 := by
        simpa only [one_smul, add_zero] using h 0 0 1
      exact (add_left_cancel hz).symm
    simpa only [zero_add, h0, RingHom.id_apply] using h 0 v r

private theorem symmetric_clifford_trace
    (X : Fin 5 → T) (g : T → T →ₗ[ℝ] ℝ)
    (hg : ∀ v w, g v w = g w v)
    (hFrame : ∀ v : T, (∑ i : Fin 5, g (X i) v • X i) = v)
    (K : T → T) (hK : ∀ v w, g v (K w) = g w (K v))
    (F : T →ₗ[ℝ] M) (C : T → M →ₗ[ℝ] P) (z : P)
    (hCliff : ∀ v w, C v (F w) + C w (F v) = ((-2 : ℝ) * g v w) • z) :
    (∑ i : Fin 5, C (X i) (F (K (X i)))) = -(∑ i : Fin 5, g (K (X i)) (X i)) • z := by
  let a (i j : Fin 5) : ℝ := g (X j) (K (X i))
  let term (i j : Fin 5) : P := a i j • C (X i) (F (X j))
  let S : P := ∑ i : Fin 5, ∑ j : Fin 5, term i j
  have hExpansion : (∑ i : Fin 5, C (X i) (F (K (X i)))) = S := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = C (X i) (F (∑ j : Fin 5, a i j • X j)) :=
        congrArg (fun v : T => C (X i) (F v)) (hFrame (K (X i))).symm
      _ = _ := by simp only [term, map_sum, map_smul]
  have hSwap : (∑ i : Fin 5, ∑ j : Fin 5, term j i) = S := by
    exact Finset.sum_comm
  have hTerm (i j : Fin 5) :
      term i j + term j i = ((-2 : ℝ) * (a i j * g (X i) (X j))) • z := by
    have ha : a j i = a i j := hK (X i) (X j)
    calc
      _ = a i j • (C (X i) (F (X j)) + C (X j) (F (X i))) := by
        change a i j • C (X i) (F (X j)) + a j i • C (X j) (F (X i)) = _
        rw [ha, smul_add]
      _ = _ := by rw [hCliff, smul_smul]; ring_nf
  have hRow (i : Fin 5) : (∑ j : Fin 5, a i j * g (X i) (X j)) = g (K (X i)) (X i) := by
    have h := congrArg (g (X i)) (hFrame (K (X i)))
    simpa only [a, map_sum, map_smul, smul_eq_mul, hg (X i) (K (X i))] using h
  have hTwice : S + S = ((-2 : ℝ) * (∑ i : Fin 5, g (K (X i)) (X i))) • z := by
    calc
      _ = ∑ i : Fin 5, ∑ j : Fin 5, (term i j + term j i) := by
        simp only [Finset.sum_add_distrib, hSwap, S]
      _ = _ := by
        simp only [hTerm, ← Finset.sum_smul, ← Finset.mul_sum, hRow]
  calc
    _ = S := hExpansion
    _ = (2 : ℝ)⁻¹ • (S + S) := by
      rw [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
    _ = _ := by rw [hTwice, smul_smul]; ring_nf

private theorem contracted_clifford_covariance
    (X : Fin 5 → T) (g : T → T →ₗ[ℝ] ℝ)
    (hg : ∀ v w, g v w = g w v)
    (hFrame : ∀ v : T, (∑ i : Fin 5, g (X i) v • X i) = v)
    (K : T → T) (hK : ∀ v w, g v (K w) = g w (K v))
    (C : T → P →ₗ[ℝ] M) (D : T → M →ₗ[ℝ] P)
    (hLin : ∀ z v w (r : ℝ), C (v + r • w) z = C v z + r • C w z)
    (hCliff : ∀ v w z, D v (C w z) + D w (C v z) = ((-2 : ℝ) * g v w) • z)
    (B : T →ₗ[ℝ] P) (w : T) (z : P) :
    (∑ i : Fin 5, D (X i) (C (K (X i)) z + C w (B (X i)))) +
      D w (∑ i : Fin 5, C (X i) (B (X i))) =
        (-2 : ℝ) • B w - (∑ i : Fin 5, g (K (X i)) (X i)) • z := by
  let F : T →ₗ[ℝ] M := linearOfAddSmul (fun v => C v z) (hLin z)
  have hTrace :
      (∑ i : Fin 5, D (X i) (C (K (X i)) z)) = -(∑ i : Fin 5, g (K (X i)) (X i)) • z :=
    symmetric_clifford_trace X g hg hFrame K hK F D z (fun v y => hCliff v y z)
  have hB : (∑ i : Fin 5, g (X i) w • B (X i)) = B w := by
    simpa only [map_sum, map_smul] using congrArg B (hFrame w)
  have hFirst :
      (∑ i : Fin 5, (D (X i) (C w (B (X i))) + D w (C (X i) (B (X i))))) =
        (-2 : ℝ) • B w := by
    simp_rw [hCliff, ← smul_smul]
    rw [← Finset.smul_sum, hB]
  simp only [map_add, map_sum, Finset.sum_add_distrib] at hFirst ⊢
  rw [hTrace, add_assoc, hFirst]
  rw [sub_eq_add_neg, neg_smul, add_comm]

end CliffordSum

run_cmd b644Boundary "SYMMETRIC_CLIFFORD_TRACE_AND_PARSEVAL_CONTRACTION"

private def metricRow (p : S4) (v : TangentSpace (𝓡 4) p) :
    TangentSpace (𝓡 4) p →ₗ[ℝ] ℝ :=
  (innerSL ℝ (S4OutwardNativeOrientation.ambientColumn p v)).toLinearMap.comp
    (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).toLinearMap

private theorem metricRow_apply (p : S4) (v w : TangentSpace (𝓡 4) p) :
    metricRow p v w = roundInner p v w := rfl

private def originalAnticommutatorClaim : Prop :=
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (u : TangentSpace (𝓡 4) q),
        A (fun r => f r • s r) q u = f q • A s q u + (mvfderiv (𝓡 4) f q u) • s q) →
    ∀ (U : Set S4), IsOpen U →
    ∀ (W : (q : S4) → TangentSpace (𝓡 4) q),
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 q (W q)) U →
    ∀ p ∈ U,
    let K := fun u : TangentSpace (𝓡 4) p =>
      S4NativeProjectedConnection.projectedConnection W p u
    (∀ u v : TangentSpace (𝓡 4) p, roundInner p u (K v) = roundInner p v (K u)) →
    let δ := S4RoundWeightedDivergence.roundDivergence W p
    let DP := S4TwistedDirac.diracPlus E A
    let DM := S4TwistedDirac.diracMinus E A
    let AP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let AM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let CP := fun (s : (q : S4) → TwistedPlus E q) q => twistedCliffordPlus E q (W q) (s q)
    let CM := fun (t : (q : S4) → TwistedMinus E q) q => twistedCliffordMinus E q (W q) (t q)
    (∀ (s : (q : S4) → TwistedPlus E q),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q)) p →
      DM (CP s) p + CM (DP s) p =
        (-2 : ℝ) • AP s p (W p) - δ • s p) ∧
    ∀ (t : (q : S4) → TwistedMinus E q),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (t q)) p →
      DP (CM t) p + CP (DM t) p =
        (-2 : ℝ) • AM t p (W p) - δ • t p

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem original_dirac_clifford_gradient_anticommutator_is_covariant_transport_and_divergence : originalAnticommutatorClaim.{u} := by
  unfold originalAnticommutatorClaim
  intro _S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro hC U hU W hW p hp hK
  let K (v : TangentSpace (𝓡 4) p) :=
    S4NativeProjectedConnection.projectedConnection W p v
  let δ := S4RoundWeightedDivergence.roundDivergence W p
  let g := metricRow p
  let X (i : Fin 5) : TangentSpace (𝓡 4) p :=
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
  let AP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let AM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let DP := S4TwistedDirac.diracPlus E A
  let DM := S4TwistedDirac.diracMinus E A
  let CP (s : (q : S4) → TwistedPlus E q) (q : S4) := twistedCliffordPlus E q (W q) (s q)
  let CM (s : (q : S4) → TwistedMinus E q) (q : S4) := twistedCliffordMinus E q (W q) (s q)
  let cP (v : TangentSpace (𝓡 4) p) : TwistedPlus E p →ₗ[ℝ] TwistedMinus E p :=
    ((twistedCliffordPlus E p v).restrictScalars ℝ).toLinearMap
  let cM (v : TangentSpace (𝓡 4) p) : TwistedMinus E p →ₗ[ℝ] TwistedPlus E p :=
    ((twistedCliffordMinus E p v).restrictScalars ℝ).toLinearMap
  have hg (v w : TangentSpace (𝓡 4) p) : g v w = g w v := by
    change roundInner p v w = roundInner p w v
    exact real_inner_comm (S4OutwardNativeOrientation.ambientColumn p w)
      (S4OutwardNativeOrientation.ambientColumn p v)
  have hFrame (v : TangentSpace (𝓡 4) p) : (∑ i : Fin 5, g (X i) v • X i) = v :=
    (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 v
  have hδ : δ = ∑ i : Fin 5, g (K (X i)) (X i) :=
    (S4RoundWeightedDivergence.roundDivergence_exact W).1 p
  have hReadP (s : (q : S4) → TwistedPlus E q) :
      DP s p = ∑ i : Fin 5, cP (X i) (AP s p (X i)) := by
    have h := congrFun (congrFun (S4TwistedDirac.dirac_data_values.1 E A) s) p
    exact h.trans (congrFun (congrFun (congrFun
      S4TwistedDiracContraction.contraction_data_values.2.1 E) p) (AP s p))
  have hReadM (s : (q : S4) → TwistedMinus E q) :
      DM s p = ∑ i : Fin 5, cM (X i) (AM s p (X i)) := by
    have h := congrFun (congrFun (S4TwistedDirac.dirac_data_values.2 E A) s) p
    exact h.trans (congrFun (congrFun (congrFun
      S4TwistedDiracContraction.contraction_data_values.2.2 E) p) (AM s p))
  have hLinP (z : TwistedPlus E p) (v w : TangentSpace (𝓡 4) p) (r : ℝ) :
      cP (v + r • w) z = cP v z + r • cP w z := by
    change twistedCliffordPlus E p (v + r • w) z =
      twistedCliffordPlus E p v z + r • twistedCliffordPlus E p w z
    simpa only [_root_.add_apply, _root_.smul_apply] using
      DFunLike.congr_fun (twisted_clifford_real_tangent_linearity.1 E p v w r) z
  have hLinM (z : TwistedMinus E p) (v w : TangentSpace (𝓡 4) p) (r : ℝ) :
      cM (v + r • w) z = cM v z + r • cM w z := by
    change twistedCliffordMinus E p (v + r • w) z =
      twistedCliffordMinus E p v z + r • twistedCliffordMinus E p w z
    simpa only [_root_.add_apply, _root_.smul_apply] using
      DFunLike.congr_fun (twisted_clifford_real_tangent_linearity.2 E p v w r) z
  have hRelP (v w : TangentSpace (𝓡 4) p) (z : TwistedPlus E p) :
      cM v (cP w z) + cM w (cP v z) = ((-2 : ℝ) * g v w) • z := by
    calc
      _ = ((-2 : ℂ) * (roundInner p v w : ℂ)) • z :=
        twisted_clifford_relations.1 E p v w z
      _ = ((((-2 : ℝ) * g v w : ℝ) : ℂ)) • z := by
        simp only [metricRow_apply, g, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      _ = _ := by
        change (algebraMap ℝ ℂ ((-2 : ℝ) * g v w)) • z = _
        exact algebraMap_smul ℂ ((-2 : ℝ) * g v w) z
  have hRelM (v w : TangentSpace (𝓡 4) p) (z : TwistedMinus E p) :
      cP v (cM w z) + cP w (cM v z) = ((-2 : ℝ) * g v w) • z := by
    calc
      _ = ((-2 : ℂ) * (roundInner p v w : ℂ)) • z :=
        twisted_clifford_relations.2 E p v w z
      _ = ((((-2 : ℝ) * g v w : ℝ) : ℂ)) • z := by
        simp only [metricRow_apply, g, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      _ = _ := by
        change (algebraMap ℝ ℂ ((-2 : ℝ) * g v w)) • z = _
        exact algebraMap_smul ℂ ((-2 : ℝ) * g v w) z
  run_tac do liftM (b644Boundary "ACTUAL_B176_B214_RAW_DIRAC_AND_TWO_CLIFFORD_SIGNS")
  constructor
  · intro s hs
    change DM (CP s) p + cM (W p) (DP s p) = (-2 : ℝ) • AP s p (W p) - δ • s p
    have hCov (v : TangentSpace (𝓡 4) p) :
        AM (CP s) p v = cP (K v) (s p) + cP (W p) (AP s p v) :=
      S4TwistedCliffordCovariance.twisted_connection_clifford_covariance.1 E A hC
        U hU W hW p hp s hs v
    rw [hReadM (CP s), hReadP s, hδ]
    simp only [hCov]
    exact contracted_clifford_covariance X g hg hFrame K hK cP cM hLinP hRelP
      (AP s p).toLinearMap (W p) (s p)
  · intro s hs
    change DP (CM s) p + cP (W p) (DM s p) = (-2 : ℝ) • AM s p (W p) - δ • s p
    have hCov (v : TangentSpace (𝓡 4) p) :
        AP (CM s) p v = cM (K v) (s p) + cM (W p) (AM s p v) :=
      S4TwistedCliffordCovariance.twisted_connection_clifford_covariance.2 E A hC
        U hU W hW p hp s hs v
    rw [hReadP (CM s), hReadM s, hδ]
    simp only [hCov]
    exact contracted_clifford_covariance X g hg hFrame K hK cM cP hLinM hRelM
      (AM s p).toLinearMap (W p) (s p)

run_cmd b644Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeDiracRadialCliffordAnticommutator
