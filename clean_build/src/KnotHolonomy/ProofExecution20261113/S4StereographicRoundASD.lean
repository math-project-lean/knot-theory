import KnotHolonomy.ProofExecution20261113.S4NativeRoundHodgeTwo
import KnotHolonomy.ProofExecution20261113.S4NativeGaugeCurvatureBivector
import KnotHolonomy.ProofExecution20261113.S4PositiveDiracSquareRoundASD
import KnotHolonomy.FullContracts20261013.ASDGeometry
import KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric

noncomputable section

open Bundle Manifold Module InnerProductSpace
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff BigOperators InnerProductSpace TensorProduct Topology
  Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4StereographicRoundASD

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B221:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1a9c953e90d2_B221_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B221" then
    IO.FS.withFile "B221_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem roundInner_smul_both (p : S4StereographicMetric.S4) (r : ℝ)
    (v z : TangentSpace (𝓡 4) p) :
    S4StereographicMetric.roundInner p (r • v) (r • z) =
      r ^ 2 * S4StereographicMetric.roundInner p v z := by
  simp only [S4StereographicMetric.roundInner, map_smul, real_inner_smul_left,
    real_inner_smul_right, pow_two, mul_assoc]

private theorem normalized_chart_frame (c : Bool) (x : S4StereographicMetric.E4) :
    let p := S4StereographicMetric.sphereMap c x
    ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p),
      (∀ i, b i = (S4StereographicMetric.conformalFactor x)⁻¹ •
        S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i)) ∧
      b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
      (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) =
        if i = j then 1 else 0) := by
  intro p
  let factor := S4StereographicMetric.conformalFactor x
  have hfactor : 0 < factor := S4StereographicMetric.conformalFactor_positive x
  let scale : ℝ := factor⁻¹
  have hscale : 0 < scale := inv_pos.mpr hfactor
  let b₀ := S4OutwardNativeOrientation.chartTangentBasis c x
  let units : Fin 4 → ℝˣ := fun _ => Units.mk0 scale hscale.ne'
  let b := b₀.unitsSMul units
  have hb (i : Fin 4) : b i = scale • b₀ i := by
    exact Basis.unitsSMul_apply (v := b₀) (w := units) i
  have hor : b.orientation = b₀.orientation := by
    symm
    apply (b₀.orientation_eq_iff_det_pos b).2
    change 0 < b₀.det (b₀.unitsSMul units)
    rw [Basis.det_unitsSMul_self]
    change 0 < ∏ _i : Fin 4, scale
    exact Finset.prod_pos fun _ _ => hscale
  refine ⟨b, ?_, hor.trans (S4OutwardNativeOrientation.chart_orientation c x), ?_⟩
  · intro i
    rw [hb, show b₀ i = _ from S4OutwardNativeOrientation.chartTangentBasis_apply c x i]
  · intro i j
    have hinner : inner ℝ (S4StereographicMetric.basis i) (S4StereographicMetric.basis j) =
        if i = j then 1 else 0 := by
      simpa only [S4StereographicMetric.basis, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j
    have hnorm : scale ^ 2 * factor ^ 2 = 1 := by
      rw [← mul_pow, show scale * factor = 1 from inv_mul_cancel₀ hfactor.ne', one_pow]
    rw [hb i, hb j, roundInner_smul_both]
    change scale ^ 2 * S4StereographicMetric.roundInner (S4StereographicMetric.sphereMap c x)
      (S4OutwardNativeOrientation.chartTangentBasis c x i)
      (S4OutwardNativeOrientation.chartTangentBasis c x j) = _
    rw [S4OutwardNativeOrientation.chartTangentBasis_apply,
      S4OutwardNativeOrientation.chartTangentBasis_apply,
      (S4StereographicMetric.native_metric c x
        (S4StereographicMetric.basis i) (S4StereographicMetric.basis j)).2.2, hinner]
    change scale ^ 2 * (factor ^ 2 * (if i = j then 1 else 0)) = _
    rw [← mul_assoc, hnorm, one_mul]

private theorem wedge_pair_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (r : ℝ) (v z : M) :
    exteriorPower.ιMulti ℝ 2 ![r • v, r • z] = r ^ 2 • exteriorPower.ιMulti ℝ 2 ![v, z] := by
  have ht : ![r • v, r • z] = (fun i : Fin 2 => r • (![v, z] : Fin 2 → M) i) := by
    funext i
    fin_cases i <;> rfl
  rw [ht]
  simpa only [Fin.prod_univ_two, pow_two] using
    (exteriorPower.ιMulti ℝ 2 (M := M)).map_smul_univ (fun _ : Fin 2 => r) ![v, z]

run_cmd recordBoundary "NORMALIZED_CHART_FRAME_END"

theorem roundHodgeTwo_stereographic_pairs :
  ∀ (c : Bool) (x : S4StereographicMetric.E4),
  let p := S4StereographicMetric.sphereMap c x;
  let w := fun i : Fin 6 => exteriorPower.ιMulti ℝ 2
    ![S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis (ASDGeometry.pairFirst i)),
      S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis (ASDGeometry.pairSecond i))];
  ∀ i : Fin 6, S4NativeRoundHodgeTwo.roundHodgeTwo p (w i) = w (ASDGeometry.complementaryPair i) := by
  intro c x p w i
  obtain ⟨b, hb, hor, hgram⟩ := normalized_chart_frame c x
  let scale := (S4StereographicMetric.conformalFactor x)⁻¹
  have hscale : 0 < scale := inv_pos.mpr (S4StereographicMetric.conformalFactor_positive x)
  have hw (j : Fin 6) :
      exteriorPower.ιMulti ℝ 2 ![b (ASDGeometry.pairFirst j), b (ASDGeometry.pairSecond j)] =
        scale ^ 2 • w j := by
    rw [hb (ASDGeometry.pairFirst j), hb (ASDGeometry.pairSecond j), wedge_pair_smul]
  have hh := (S4NativeRoundHodgeTwo.roundHodgeTwo_exact p).2 b hor hgram i
  rw [hw i, hw (ASDGeometry.complementaryPair i), map_smul] at hh
  have hinv := congrArg (fun y : ⋀[ℝ]^2 (TangentSpace (𝓡 4) p) => (scale ^ 2)⁻¹ • y) hh
  simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hscale.ne'), one_smul] using hinv

run_cmd recordBoundary "UNSCALED_HODGE_PAIRS_END"

private theorem pair_labels_cover :
    ∀ i j : Fin 4, i ≠ j →
      ∃ k : Fin 6, (i, j) = (ASDGeometry.pairFirst k, ASDGeometry.pairSecond k) ∨
        (i, j) = (ASDGeometry.pairSecond k, ASDGeometry.pairFirst k) := by
  decide

private theorem alternating_swap_pair {M N : Type*}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (H : M [⋀^Fin 2]→ₗ[ℝ] N) (v z : M) :
    H ![z, v] = -H ![v, z] := by
  have ht : (![v, z] : Fin 2 → M) ∘ Equiv.swap 0 1 = ![z, v] := by
    funext i
    fin_cases i <;> rfl
  rw [← ht]
  exact H.map_swap ![v, z] (by decide : (0 : Fin 2) ≠ 1)

private theorem coordinate_pairs_determine {M N : Type*}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (b : Basis (Fin 4) ℝ M) (G : (⋀[ℝ]^2 M) →ₗ[ℝ] N)
    (hz : ∀ i : Fin 6,
      G (exteriorPower.ιMulti ℝ 2 ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) =
        0) : G = 0 := by
  let E : (M [⋀^Fin 2]→ₗ[ℝ] N) ≃ₗ[ℝ] ((⋀[ℝ]^2 M) →ₗ[ℝ] N) :=
    exteriorPower.alternatingMapLinearEquiv
  apply E.symm.injective
  apply b.ext_alternating
  intro v hv
  have hne : v 0 ≠ v 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hv h)
  have ht : (fun k : Fin 2 => b (v k)) = ![b (v 0), b (v 1)] := by
    funext k
    fin_cases k <;> rfl
  change (E.symm G) (fun k : Fin 2 => b (v k)) =
    (E.symm 0) (fun k : Fin 2 => b (v k))
  rw [ht]
  have hzero : (E.symm 0) ![b (v 0), b (v 1)] = 0 := by
    simp only [E, exteriorPower.alternatingMapLinearEquiv_symm_apply,
      LinearMap.compAlternatingMap_apply, LinearMap.zero_apply]
  rw [hzero]
  obtain ⟨k, hk | hk⟩ := pair_labels_cover (v 0) (v 1) hne
  · obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hk
    rw [hfirst, hsecond]
    simpa only [E, exteriorPower.alternatingMapLinearEquiv_symm_apply,
      LinearMap.compAlternatingMap_apply] using hz k
  · obtain ⟨hsecond, hfirst⟩ := Prod.mk.inj hk
    rw [hsecond, hfirst, alternating_swap_pair]
    simp only [E, exteriorPower.alternatingMapLinearEquiv_symm_apply,
      LinearMap.compAlternatingMap_apply, hz k, neg_zero]

run_cmd recordBoundary "ALTERNATING_PAIR_SPAN_END"

theorem nativeRoundGaugeSelfDualAt_stereographic_iff :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
        A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
    (a : S4StereographicMetric.S4) (c : Bool) (x : S4StereographicMetric.E4),
  let p := S4StereographicMetric.sphereMap c x;
  let w := fun i : Fin 6 => exteriorPower.ιMulti ℝ 2
    ![S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis (ASDGeometry.pairFirst i)),
      S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis (ASDGeometry.pairSecond i))];
  ∀ (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  let F := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp;
  S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0 ↔
    ∀ i : Fin 6, F (w i) + F (w (ASDGeometry.complementaryPair i)) = 0 := by
  intro E A hA hC a c x p w hp F
  let G := F + F.comp (S4NativeRoundHodgeTwo.roundHodgeTwo p).toLinearMap
  have hread : S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp =
      (1 / 2 : ℝ) • G :=
    S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt_exact E A hA hC a p hp
  have hpair (i : Fin 6) : G (w i) = F (w i) + F (w (ASDGeometry.complementaryPair i)) := by
    change F (w i) + F (S4NativeRoundHodgeTwo.roundHodgeTwo p (w i)) = _
    have hi : S4NativeRoundHodgeTwo.roundHodgeTwo p (w i) = w (ASDGeometry.complementaryPair i) :=
      roundHodgeTwo_stereographic_pairs c x i
    rw [hi]
  rw [hread]
  constructor
  · intro h i
    rw [← hpair i]
    have hs : (1 / 2 : ℝ) • G (w i) = 0 := LinearMap.congr_fun h (w i)
    have htwice : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    have he := congrArg (fun y => (2 : ℝ) • y) hs
    simpa only [smul_smul, htwice, one_smul, smul_zero] using he
  · intro h
    let b := S4OutwardNativeOrientation.chartTangentBasis c x
    have hz (i : Fin 6) :
        G (exteriorPower.ιMulti ℝ 2 ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) =
          0 := by
      simpa only [b, S4OutwardNativeOrientation.chartTangentBasis_apply] using
        (hpair i).trans (h i)
    rw [coordinate_pairs_determine b G hz, smul_zero]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4StereographicRoundASD
