import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoverJetIsItsActualCovariantPullback
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoordinateRowsHaveTheirActualPhysicalBounds
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisExteriorCyclicUsesItsActualPhysicalTrace

universe u

open private physical_jet_tail_rows native_cyclic_trace exterior aTriple bTriple cTriple from
  KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows
open private multilinear_value_le_from_orthonormal_coefficients from
  KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoordinateRowsHaveTheirActualPhysicalBounds
open PhysicalTangentMetric FirstCovariantTensor

private theorem pair_swap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : H [⋀^Fin 2]→L[ℝ] ℝ) (v w : H) : B ![v,w] = -B ![w,v] := by
  have h := B.toAlternatingMap.map_swap (![w,v]) (i := 0) (j := 1) (by decide)
  have ha : (![w,v] : Fin 2 → H) ∘ Equiv.swap 0 1 = ![v,w] := by
    funext i
    fin_cases i <;> rfl
  rw [ha] at h
  exact h

private theorem exterior_three_value
    {α : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)} {z : Model 4}
    (hα : DifferentiableAt ℝ α z) (u v w : Model 4) :
    extDeriv α z ![u,v,w] =
      fderiv ℝ (fun y => α y ![v,w]) z u +
      fderiv ℝ (fun y => α y ![w,u]) z v +
      fderiv ℝ (fun y => α y ![u,v]) z w := by
  let t : Fin 3 → Model 4 := ![u,v,w]
  have h0 : (0 : Fin 3).removeNth t = ![v,w] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth t = ![u,w] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth t = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have hs : (fun y => α y ![u,w]) = fun y => -(α y ![w,u]) :=
    funext fun y => pair_swap (α y) u w
  change extDeriv α z t = _
  rw [extDeriv_apply hα, Fin.sum_univ_three, h0, h1, h2, hs]
  norm_num [t, fderiv_fun_neg]

private theorem physical_cyclic_frame_bound (J : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ k i j : Fin 4, J (k,j,i) = -J (k,i,j))
    (hself : ∀ (k : Fin 4) (i : Fin 6),
      J (k,ASDGeometry.pairFirst i,ASDGeometry.pairSecond i) =
        σ * J (k,ASDGeometry.pairFirst (ASDGeometry.complementaryPair i),
          ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))) :
    ∀ a b c : Fin 4,
      |J (a,b,c) + J (b,c,a) + J (c,a,b)| ≤
        ‖(WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, J (j,j,i))) :
          EuclideanSpace ℝ (Fin 4))‖ := by
  let T : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, J (j,j,i)))
  let C (a b c : Fin 4) := J (a,b,c) + J (b,c,a) + J (c,a,b)
  have hrot (a b c : Fin 4) : C b c a = C a b c := by
    dsimp [C]
    ring
  have hswap (a b c : Fin 4) : C a c b = -C a b c := by
    dsimp [C]
    rw [hs a b c, hs c a b, hs b c a]
    ring
  have hdup (a b : Fin 4) : C a a b = 0 := by
    have hd := hs b a a
    dsimp [C]
    rw [hs a a b]
    linarith
  have hstd (i : Fin 4) : |C (aTriple i) (bTriple i) (cTriple i)| ≤ ‖T‖ := by
    change |exterior J i| ≤ ‖T‖
    rw [native_cyclic_trace J σ hσ hs hself i]
    rcases hσ with h | h
    · rw [h, one_mul]
      exact PiLp.norm_apply_le (p := 2) T i
    · rw [h, neg_one_mul, abs_neg]
      exact PiLp.norm_apply_le (p := 2) T i
  have hcases : ∀ a b c : Fin 4,
      a = b ∨ b = c ∨ c = a ∨ ∃ i : Fin 4,
      let u := aTriple i
      let v := bTriple i
      let w := cTriple i
      (a = u ∧ b = v ∧ c = w) ∨ (a = v ∧ b = w ∧ c = u) ∨ (a = w ∧ b = u ∧ c = v) ∨
      (a = u ∧ b = w ∧ c = v) ∨ (a = w ∧ b = v ∧ c = u) ∨ (a = v ∧ b = u ∧ c = w) := by
    decide
  intro a b c
  change |C a b c| ≤ ‖T‖
  rcases hcases a b c with h | h | h | ⟨i, hi⟩
  · subst b
    rw [hdup, abs_zero]
    exact norm_nonneg _
  · subst c
    rw [← hrot a b b, hdup, abs_zero]
    exact norm_nonneg _
  · subst c
    rw [hrot a a b, hdup, abs_zero]
    exact norm_nonneg _
  · dsimp only at hi
    rcases hi with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact hstd i
    · rw [hrot]
      exact hstd i
    · rw [hrot, hrot]
      exact hstd i
    · rw [hswap, abs_neg]
      exact hstd i
    · rw [hrot, hswap, abs_neg]
      exact hstd i
    · rw [hrot, hrot, hswap, abs_neg]
      exact hstd i

private def cyclic_perm : Fin 3 ≃ Fin 3 where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem cyclic_multilinear_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : OrthonormalBasis (Fin 4) ℝ H) (J : H [×3]→L[ℝ] ℝ)
    (w : Fin 3 → H) {R B : ℝ} (hR : 0 ≤ R) (hw : ∀ i, ‖w i‖ ≤ R)
    (hJ : ∀ a b c : Fin 4,
      |J ![e a,e b,e c] + J ![e b,e c,e a] + J ![e c,e a,e b]| ≤ B) :
    |J ![w 0,w 1,w 2] + J ![w 1,w 2,w 0] + J ![w 2,w 0,w 1]| ≤ 64 * R^3 * B := by
  let C : H [×3]→L[ℝ] ℝ :=
    J + J.domDomCongr cyclic_perm + J.domDomCongr cyclic_perm.symm
  have hc (v : Fin 3 → H) :
      C v = J ![v 0,v 1,v 2] + J ![v 1,v 2,v 0] + J ![v 2,v 0,v 1] := by
    have h0 : v = ![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
    have h1 : v ∘ cyclic_perm = ![v 1,v 2,v 0] := by
      funext i
      fin_cases i <;> rfl
    have h2 : v ∘ cyclic_perm.symm = ![v 2,v 0,v 1] := by
      funext i
      fin_cases i <;> rfl
    change J v + J (v ∘ cyclic_perm) + J (v ∘ cyclic_perm.symm) = _
    rw [h1,h2]
    exact congrArg (fun x => x + J ![v 1,v 2,v 0] + J ![v 2,v 0,v 1]) (congrArg J h0)
  have hFrame (a : Fin 3 → Fin 4) : |C (fun i => e (a i))| ≤ B := by
    rw [hc]
    exact hJ (a 0) (a 1) (a 2)
  have h := multilinear_value_le_from_orthonormal_coefficients e C w hR hw hFrame
  rw [hc] at h
  norm_num at h ⊢
  exact h

private theorem cover_christoffel_symmetric
    (g : SmoothMetric (n := 4) (Model 4)) (z v w : Model 4) :
    originalCoverChristoffelLinear g z v w = originalCoverChristoffelLinear g z w v := by
  rw [original_cover_christoffel_linear_value, original_cover_christoffel_linear_value]
  unfold originalCoverChristoffel
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [ChartLeviCivita.christoffel_lower_symmetric g 0 z o i j]
  ring

def ExpectedWholeB4431M : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let g := S.metricData.metric;
    let E := Model 4;
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      ∀ (L : Set E), IsCompact L →
      let _ := hG;
      ∃ c : ℝ, 0 < c ∧ ∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
        let tensor := fun q => (β q).toContinuousMultilinearMap;
        CovariantSobolev.SmoothTensor ℝ tensor →
        (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
        ContDiffOn ℝ ∞ lift U →
        (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
        let trace := fun q => (WithLp.toLp 2 (fun i : Fin 4 => -(∑ k : Fin 4,
          CovariantSobolev.jetAt ℝ g Dref tensor 1 q ![e q k,e q k,e q i])) :
          EuclideanSpace ℝ (Fin 4));
        (∀ z ∈ U, ∀ u v w : E, extDeriv lift z ![u,v,w] =
          fderiv ℝ (fun y => lift y ![v,w]) z u +
          fderiv ℝ (fun y => lift y ![w,u]) z v +
          fderiv ℝ (fun y => lift y ![u,v]) z w) ∧
        ∀ z : D, z.val ∈ L → ∀ a k l : Fin 4,
          let u := b a;
          let v := b k;
          let w := b l;
          (extDeriv lift z.val ![u,v,w] =
            CovariantSobolev.jetAt ℝ g Dref tensor 1 (φ z) ![j z u,j z v,j z w] +
            CovariantSobolev.jetAt ℝ g Dref tensor 1 (φ z) ![j z v,j z w,j z u] +
            CovariantSobolev.jetAt ℝ g Dref tensor 1 (φ z) ![j z w,j z u,j z v]) ∧
          |extDeriv lift z.val ![u,v,w]| ≤ c * ‖trace (φ z)‖

/-- Actual chart exterior differentiation is the cyclic physical first jet and its compact trace bound. -/
theorem the_same_original_scalar_axis_exterior_cyclic_uses_its_actual_physical_trace :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let g := S.metricData.metric;
    let E := Model 4;
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      ∀ (L : Set E), IsCompact L →
      let _ := hG;
      ∃ c : ℝ, 0 < c ∧ ∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
        let tensor := fun q => (β q).toContinuousMultilinearMap;
        CovariantSobolev.SmoothTensor ℝ tensor →
        (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
        ContDiffOn ℝ ∞ lift U →
        (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
        let trace := fun q => (WithLp.toLp 2 (fun i : Fin 4 => -(∑ k : Fin 4,
          CovariantSobolev.jetAt ℝ g Dref tensor 1 q ![e q k,e q k,e q i])) :
          EuclideanSpace ℝ (Fin 4));
        (∀ z ∈ U, ∀ u v w : E, extDeriv lift z ![u,v,w] =
          fderiv ℝ (fun y => lift y ![v,w]) z u +
          fderiv ℝ (fun y => lift y ![w,u]) z v +
          fderiv ℝ (fun y => lift y ![u,v]) z w) ∧
        ∀ z : D, z.val ∈ L → ∀ a k l : Fin 4,
          let u := b a;
          let v := b k;
          let w := b l;
          (extDeriv lift z.val ![u,v,w] =
            CovariantSobolev.jetAt ℝ g Dref tensor 1 (φ z) ![j z u,j z v,j z w] +
            CovariantSobolev.jetAt ℝ g Dref tensor 1 (φ z) ![j z v,j z w,j z u] +
            CovariantSobolev.jetAt ℝ g Dref tensor 1 (φ z) ![j z w,j z u,j z v]) ∧
          |extDeriv lift z.val ![u,v,w]| ≤ c * ‖trace (φ z)‖ := by
  classical
  intro K disk ν omega S G P
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro g E F Dref e b hG s C U D φ j L hL
  let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
  let Γ := originalCoverChristoffelLinear gc
  obtain ⟨R, hR, hMetricBound⟩ := original_cover_metric_coordinates_bounded_on_compact gc L hL
  let c := 64 * R^3
  refine ⟨c, by dsimp only [c]; positivity, ?_⟩
  intro β lift tensor hSmooth hSelf hLift hRead trace
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  have hExterior (z : E) (hz : z ∈ U) (u v w : E) :=
    exterior_three_value ((hLift.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) u v w
  refine ⟨hExterior, ?_⟩
  obtain ⟨_, hCov, _⟩ :=
    OriginalScalarAxisCoverJetIsItsActualCovariantPullback.the_same_original_scalar_axis_cover_jet_is_its_actual_covariant_pullback
      S hG s β lift hSmooth hLift hRead
  intro z hz a k l u v w
  let q := φ z
  let J := firstTensor ℝ g Dref tensor hSmooth q
  have hJ : ⇑J = CovariantSobolev.jetAt ℝ g Dref tensor 1 q :=
    firstTensor_full_value ℝ g Dref tensor hSmooth q
  have hPull (a b c : E) : J ![j z a,j z b,j z c] =
      fderiv ℝ (fun y => lift y ![b,c]) z.val a -
        lift z.val ![Γ z.val a b,c] - lift z.val ![b,Γ z.val a c] := by
    rw [hJ]
    exact hCov z a b c
  have hΓ (v w : E) : Γ z.val v w = Γ z.val w v :=
    cover_christoffel_symmetric gc z.val v w
  have hCyc : extDeriv lift z.val ![u,v,w] =
      J ![j z u,j z v,j z w] + J ![j z v,j z w,j z u] + J ![j z w,j z u,j z v] := by
    rw [hExterior z.val z.property.1 u v w, hPull u v w, hPull v w u, hPull w u v,
      ← hΓ u v, ← hΓ u w, ← hΓ v w]
    linarith only [pair_swap (lift z.val) (Γ z.val u v) w,
      pair_swap (lift z.val) (Γ z.val u w) v,
      pair_swap (lift z.val) (Γ z.val v w) u]
  refine ⟨by simpa only [hJ] using hCyc, ?_⟩
  let H := PhysicalTangent g q
  let eH := CFCMetricReadout.originalMetricONB g q
  let JT := PhysicalTangent.physicalTensor g q J
  let x (v : E) : H := (PhysicalTangent.toNative g q).symm (j z v)
  have hx (v : E) (hv : ‖v‖ ≤ 1) : ‖x v‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
    rw [PhysicalTangent.norm_sq_eq_g]
    change g.tensor q (j z v) (j z v) ≤ R^2
    rw [actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z v v]
    have hsq : ‖v‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg v) zero_le_one).mpr hv
    calc
      _ ≤ R ^ 2 * ‖v‖ ^ 2 := hMetricBound z.val hz v
      _ ≤ R ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg R)
      _ = R ^ 2 := mul_one _
  have hFrame (i : Fin 4) : (eH i).val = e q i := by
    have h := congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i
    change PhysicalTangent.toNative g q ((CFCMetricReadout.originalMetricONB g q) i) = e q i
    rw [h, LinearEquiv.apply_symm_apply]
  have hReadJT (A B C : H) : JT ![A,B,C] = J ![A.val,B.val,C.val] := by
    change J (fun i => (![A,B,C] i).val) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  let JF : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4) := WithLp.toLp 2
    (fun i => CovariantSobolev.jetAt ℝ g Dref tensor 1 q ![e q i.1,e q i.2.1,e q i.2.2])
  let σ : ℝ := if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) then 1 else -1
  obtain ⟨hs, hself⟩ := physical_jet_tail_rows G g β hSmooth hSelf q
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hEst (i k l : Fin 4) :
      |JT ![eH i,eH k,eH l] + JT ![eH k,eH l,eH i] + JT ![eH l,eH i,eH k]| ≤
        ‖trace q‖ := by
    simp only [hReadJT, hFrame, hJ]
    exact physical_cyclic_frame_bound JF σ hσ hs hself i k l
  let t : Fin 3 → H := ![x u,x v,x w]
  have ht : ∀ i : Fin 3, ‖t i‖ ≤ R := by
    intro i
    fin_cases i
    · exact hx u (b.orthonormal.norm_eq_one a).le
    · exact hx v (b.orthonormal.norm_eq_one k).le
    · exact hx w (b.orthonormal.norm_eq_one l).le
  rw [hCyc]
  have hb := cyclic_multilinear_bound eH JT t hR.le ht hEst
  change |JT ![x u,x v,x w] + JT ![x v,x w,x u] + JT ![x w,x u,x v]| ≤ _ at hb
  rw [hReadJT,hReadJT,hReadJT] at hb
  exact hb

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisExteriorCyclicUsesItsActualPhysicalTrace
