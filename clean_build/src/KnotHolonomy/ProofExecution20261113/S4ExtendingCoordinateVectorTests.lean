import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
import KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

open Set Function Filter Bundle Manifold
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4ExtendingCoordinateVectorTests

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B256:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4ff58bfea35a_B256_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B256" then
    IO.FS.withFile "B256_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def roundChart (c : Bool) : OpenPartialHomeomorph S4 E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem roundChart_target (c : Bool) : (roundChart c).target = Set.univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem roundChart_symm (c : Bool) (x : E4) : (roundChart c).symm x = sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x)
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x)

private theorem roundChart_smooth (c : Bool) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (roundChart c) (roundChart c).source := by
  cases c
  · exact RoundS4CyclicGeometry.chartZeroOPH_smooth
  · exact RoundS4CyclicGeometry.chartInfinityOPH_smooth

private theorem smooth_native_frame_column (c : Bool) (i : Fin 4) :
    ContMDiff 𝓘(ℝ, E4) (𝓡 4).tangent ∞
      (fun x : E4 => Bundle.TotalSpace.mk' E4 (sphereMap c x) (nativeTangent c x (basis i))) := by
  have hPair : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun x : E4 => (x, basis i)) :=
    contMDiff_id.prodMk (contMDiff_const (c := basis i))
  have hPair' : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4 × E4) ∞
      (fun x : E4 => (x, basis i)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hPair
  have hLift : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4)).tangent ∞
      (fun x : E4 => (⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (basis i)⟩ :
        TangentBundle 𝓘(ℝ, E4) E4)) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E4))).comp hPair'
  exact ((sphereMap_smooth c ∞).contMDiff_tangentMap (m := ∞) (by simp)).comp hLift

run_cmd recordBoundary "ACTUAL_CHART_AND_TANGENT_LIFT_END"

private theorem native_tangent_injective (c : Bool) (x : E4) :
    Function.Injective (nativeTangent c x) := by
  intro v w h
  have hv := (native_metric c x v (v - w)).2.2
  have hw := (native_metric c x w (v - w)).2.2
  rw [h] at hv
  have hne : conformalFactor x ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (conformalFactor_positive x))
  have hInner : inner ℝ v (v - w) = inner ℝ w (v - w) :=
    mul_left_cancel₀ hne (hv.symm.trans hw)
  have hZero : inner ℝ (v - w) (v - w) = 0 := by
    rw [inner_sub_left, hInner, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hZero)

private theorem coordinate_trace_of_constant_direction (c : Bool)
    (V : (p : S4) → TangentSpace (𝓡 4) p)
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => Bundle.TotalSpace.mk' E4 p (V p)))
    {x : E4} (i : Fin 4)
    (hGerm : S4NativeStereographicVectorCoordinates.roundChartVector c V =ᶠ[𝓝 x]
      fun _ => basis i) :
    conformalFactor x ^ 4 * S4RoundWeightedDivergence.roundDivergence V (sphereMap c x) =
      fderiv ℝ (fun y : E4 => conformalFactor y ^ 4) x (basis i) := by
  let ρ := fun y : E4 => conformalFactor y ^ 4
  have hWeighted : (fun y => ρ y • S4NativeStereographicVectorCoordinates.roundChartVector c V y)
      =ᶠ[𝓝 x] fun y => ρ y • basis i := by
    filter_upwards [hGerm] with y hy
    exact congrArg (fun z : E4 => ρ y • z) hy
  have hρ : ContDiff ℝ ∞ ρ := by
    have hden : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
    exact (contDiff_const.div hden (fun y => ne_of_gt (denominator_positive y))).pow 4
  have hD := (((hρ.differentiable (by simp) x).hasFDerivAt).smul_const (basis i)).fderiv
  have hb (j : Fin 4) : inner ℝ (basis i) (basis j) = if i = j then 1 else 0 := by
    simpa only [basis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j
  rw [(S4RoundWeightedDivergence.roundDivergence_exact V).2 hV c x]
  change (∑ j : Fin 4, inner ℝ
    (fderiv ℝ (fun y => ρ y • S4NativeStereographicVectorCoordinates.roundChartVector c V y)
      x (basis j)) (basis j)) = fderiv ℝ ρ x (basis i)
  rw [hWeighted.fderiv_eq, hD]
  simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, hb, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

run_cmd recordBoundary "WEIGHTED_DIVERGENCE_GERM_END"

theorem exists_global_coordinate_direction_near_compact :
    ∀ (c : Bool) (K O : Set E4),
        IsCompact K → IsOpen O → K ⊆ O →
        ∀ i : Fin 4,
        ∃ (V : (p : S4) → TangentSpace (𝓡 4) p) (U : Set E4),
          ContMDiff (𝓡 4) (𝓡 4).tangent ∞
            (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p)) ∧
          IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧
          (∀ p : S4, p ∉ sphereMap c '' O → V p = 0) ∧
          (∀ x : E4, x ∈ U →
            V (sphereMap c x) = nativeTangent c x (basis i) ∧
            conformalFactor x ^ 4 *
                S4RoundWeightedDivergence.roundDivergence V (sphereMap c x) =
              fderiv ℝ (fun y : E4 => conformalFactor y ^ 4) x (basis i)) := by
  classical
  intro c K O hK hO hKO i
  let e := roundChart c
  let A := sphereMap c '' O
  let B := sphereMap c '' K
  have heSymm (x : E4) : e.symm x = sphereMap c x := roundChart_symm c x
  have hTarget (x : E4) : x ∈ e.target := by rw [roundChart_target c]; exact Set.mem_univ _
  have hRight (x : E4) : e (sphereMap c x) = x := by
    rw [← heSymm x]
    exact e.right_inv (hTarget x)
  have hLeft (p : S4) (hp : p ∈ e.source) : sphereMap c (e p) = p := by
    rw [← heSymm (e p)]
    exact e.left_inv hp
  have hInSource (x : E4) : sphereMap c x ∈ e.source := by
    rw [← heSymm x]
    exact e.map_target (hTarget x)
  have hA : IsOpen A := by
    have hImage : e.symm '' O = A := by
      have hFun : (e.symm : E4 → S4) = sphereMap c := funext heSymm
      rw [hFun]
    rw [← hImage]
    exact e.isOpen_image_symm_of_subset_target hO (fun x _ => hTarget x)
  have hAB : B ⊆ A := Set.image_mono hKO
  have hASource : A ⊆ e.source := by
    rintro p ⟨x, hx, rfl⟩
    exact hInSource x
  have hContinuous := (sphereMap_smooth c ∞).continuous
  have hB : IsClosed B := (hK.image hContinuous).isClosed
  have hd : Disjoint Aᶜ B := Set.disjoint_left.2 (fun _ ha hb => ha (hAB hb))
  obtain ⟨χ, hZero, hOne, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
    hA.isClosed_compl hB hd (n := ⊤)
  obtain ⟨Z, hZ, hAZ, hZeroOn⟩ := eventually_nhdsSet_iff_exists.mp hZero
  obtain ⟨W, hW, hBW, hOneOn⟩ := eventually_nhdsSet_iff_exists.mp hOne
  have hSupport : tsupport (χ : S4 → ℝ) ⊆ A := by
    have hSupportZ : Function.support (χ : S4 → ℝ) ⊆ Zᶜ := by
      intro p hp hpZ
      exact hp (hZeroOn p hpZ)
    exact (closure_minimal hSupportZ hZ.isClosed_compl).trans (by
      intro p hp
      by_contra hpa
      exact hp (hAZ hpa))
  let U := sphereMap c ⁻¹' W ∩ O
  have hU : IsOpen U := (hW.preimage hContinuous).inter hO
  have hKU : K ⊆ U := fun x hx => ⟨hBW ⟨x, hx, rfl⟩, hKO hx⟩
  let s (p : S4) : TangentSpace (𝓡 4) p :=
    if h : p ∈ e.source then
      cast (congrArg (fun q : S4 => TangentSpace (𝓡 4) q) (hLeft p h))
        (nativeTangent c (e p) (basis i))
    else 0
  have hSecBundle (p : S4) (hp : p ∈ e.source) :
      Bundle.TotalSpace.mk' E4 p (s p) =
        Bundle.TotalSpace.mk' E4 (sphereMap c (e p)) (nativeTangent c (e p) (basis i)) := by
    rw [show s p = _ from dif_pos hp]
    exact Bundle.TotalSpace.mk_cast (hLeft p hp) (nativeTangent c (e p) (basis i))
  have hLocal : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => Bundle.TotalSpace.mk' E4 p (s p)) A := by
    have heSmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ e A :=
      (roundChart_smooth c).mono hASource
    have hLift := (smooth_native_frame_column c i).comp_contMDiffOn heSmooth
    exact hLift.congr (fun p hp => hSecBundle p (hASource hp))
  let V (p : S4) := χ p • s p
  have hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p => Bundle.TotalSpace.mk' E4 p (V p)) :=
    χ.contMDiff.contMDiffOn.smul_section_of_tsupport hA hSupport hLocal
  have hOutside (p : S4) (hp : p ∉ A) : V p = 0 := by
    change χ p • s p = 0
    rw [hZeroOn p (hAZ hp), zero_smul]
  have hFrame (x : E4) (hx : x ∈ U) :
      V (sphereMap c x) = nativeTangent c x (basis i) := by
    have hχ : χ (sphereMap c x) = 1 := hOneOn _ hx.1
    change χ (sphereMap c x) • s (sphereMap c x) = _
    rw [hχ, one_smul]
    apply Bundle.TotalSpace.mk_inj.mp
    rw [hSecBundle _ (hInSource x), hRight x]
  refine ⟨V, U, hV, hU, hKU, inter_subset_right, hOutside, ?_⟩
  intro x hx
  refine ⟨hFrame x hx, coordinate_trace_of_constant_direction c V hV i ?_⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  apply native_tangent_injective c y
  exact ((S4NativeStereographicVectorCoordinates.roundChartVector_exact c V).2.1 y).trans
    (hFrame y hy)

run_cmd recordBoundary "CUTOFF_GLOBAL_FIELD_AND_EXACT_DIVERGENCE_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ExtendingCoordinateVectorTests
