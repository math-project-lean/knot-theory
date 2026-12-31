import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualFiniteClassVariation

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
local instance coefficientPathNormedGroup : NormedAddCommGroup MatrixCoefficientPath :=
  inferInstance

local instance coefficientPathNormedSpace : NormedSpace ℝ MatrixCoefficientPath :=
  inferInstance

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths

private abbrev UnitDisk := {z : ℂ // ‖z‖ ≤ 1}

private theorem slice_tangent {K : Representative} {r : ℕ}
    (Q : IntrinsicTori K r) (i : Fin r) (t : ℝ) (z : UnitDisk) :
    realCurveTangent (𝓡 3) (Q.curve i z.val) t =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Q.q i) (t, z.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (t, z.val)).symm (1, 0)) := by
  let j : ℝ → ℝ × ℂ := fun s => (s, z.val)
  have hJ : HasFDerivAt j ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const z.val t)
  have hQ := (Q.smooth_at i t z.val z.property).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Q.q i ∘ j) t
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = _
  rw [mfderiv_comp t hQ hJ.hasMFDerivAt.mdifferentiableAt,
    hJ.hasMFDerivAt.mfderiv]
  rfl

private theorem joint_curve_coefficient {K : Representative} {r : ℕ}
    (Q : IntrinsicTori K r) (A : SmoothConnection K) (i : Fin r) :
    Continuous (fun z : UnitDisk => curveCoefficientPath (𝓡 3) A.1 A.2.2 (Q.curve i z.val)
      (Q.curve_smooth i z.val z.property)) := by
  let J := 𝓘(ℝ, ℝ × ℂ)
  let cyl := (Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1
  have hQ (p : ℝ × ℂ) (hp : p ∈ cyl) :
      ContMDiffAt J (𝓡 3) ∞ (Q.q i) p := by
    have hz : p.2 ∈ Metric.closedBall (0 : ℂ) 1 := hp.2
    exact Q.smooth_at i p.1 p.2 (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
  have hQOn : ContMDiffOn J (𝓡 3) ∞ (Q.q i) cyl :=
    fun p hp => (hQ p hp).contMDiffWithinAt
  have hUnique : UniqueMDiffOn J cyl := by
    apply UniqueDiffOn.uniqueMDiffOn
    refine uniqueDiffOn_convex (convex_univ.prod (convex_closedBall (0 : ℂ) 1)) ?_
    refine ⟨(0, 0), ?_⟩
    rw [show cyl = (Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 from rfl,
      interior_prod_eq, interior_univ]
    exact ⟨Set.mem_univ _, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
  let lift (p : ℝ × ℂ) : TangentBundle J (ℝ × ℂ) :=
    ⟨p, (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (1, 0)⟩
  have hLift : Continuous lift := by
    have hSmooth : ContMDiff J J.tangent ∞ lift :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    exact hSmooth.continuous
  have hTangencyWithin : ContinuousOn (tangentMapWithin J (𝓡 3) (Q.q i) cyl ∘ lift) cyl :=
    (hQOn.continuousOn_tangentMapWithin (by simp) hUnique).comp hLift.continuousOn fun _ hp => hp
  have hTangency : ContinuousOn (tangentMap J (𝓡 3) (Q.q i) ∘ lift) cyl := by
    apply hTangencyWithin.congr
    intro p hp
    exact (tangentMapWithin_eq_tangentMap (p := lift p) (hUnique p hp)
      ((hQ p hp).mdifferentiableAt (by simp))).symm
  let joint : UnitDisk × I → ℝ × ℂ := fun p => (p.2.val, p.1.val)
  have hJoint : Continuous joint :=
    (continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)
  have hJointCyl (p : UnitDisk × I) : joint p ∈ cyl := by
    exact ⟨Set.mem_univ _, by simpa only [Metric.mem_closedBall, dist_zero_right] using p.1.property⟩
  have hBundled := hTangency.comp_continuous hJoint hJointCyl
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hEval := A.2.2.continuous.comp hBundled
  convert hEval using 1
  funext p
  change A.1 (Q.curve i p.1.val p.2.val)
    (realCurveTangent (𝓡 3) (Q.curve i p.1.val) p.2.val) =
    A.1 (Q.q i (p.2.val, p.1.val))
      (mfderiv J (𝓡 3) (Q.q i) (p.2.val, p.1.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.2.val, p.1.val)).symm (1, 0)))
  rw [slice_tangent Q i p.2.val p.1]
  rfl

private theorem finite_path_combination_continuous {m : ℕ} (f : Fin m → UnitDisk → MatrixTimePath)
    (hf : ∀ j, Continuous (f j)) :
    Continuous (fun z : UnitDisk => finitePathCombinationCLM (fun j => f j z)) := by
  let coordinate (j : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let term (j : Fin m) : MatrixTimePath →L[ℝ] ((Fin m → ℝ) →L[ℝ] MatrixTimePath) :=
    ContinuousLinearMap.smulRightL ℝ (Fin m → ℝ) MatrixTimePath (coordinate j)
  have hEq : (fun z : UnitDisk => finitePathCombinationCLM (fun j => f j z)) =
      fun z => ∑ j, term j (f j z) := by
    funext z
    apply ContinuousLinearMap.ext
    intro c
    rw [finitePathCombinationCLM_apply, sum_apply]
    rfl
  rw [hEq]
  exact continuous_finsetSum _ fun j _ => (term j).continuous.comp (hf j)

theorem the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths :
  ∀ (K : Representative) (P : IntrinsicGenerator K),
    let Disk := {z : ℂ // ‖z‖ ≤ 1}
    let path := fun (A : SmoothConnection K) (i : Fin P.arity) (z : Disk) =>
      curveCoefficientPath (𝓡 3) A.1 A.2.2 (P.tori.curve i z.val)
        (P.tori.curve_smooth i z.val z.property)
    (∀ (A : SmoothConnection K) (i : Fin P.arity), Continuous (path A i)) ∧
    Continuous (fun z : Disk => P.disk_density.density z.val) ∧
    ∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K),
      let B := fun (p : (Fin m → ℝ) × Disk) (i : Fin P.arity) =>
        matrixMultiplicationPath (path (affineConnection A V p.1) i p.2)
      let E := fun (z : Disk) (i : Fin P.arity) =>
        matrixMultiplicationPathCLM.comp (finitePathCombinationCLM (fun j : Fin m => path (V j) i z))
      Continuous B ∧ Continuous (fun z : Disk => E z) ∧
      ∀ (c₀ : Fin m → ℝ) (r : ℝ), 0 ≤ r →
        ∃ M > (0 : ℝ),
          (∀ c ∈ Metric.closedBall c₀ r, ∀ z : Disk, ∀ i : Fin P.arity, ‖B (c,z) i‖ ≤ M) ∧
          (∀ (z : Disk) (i : Fin P.arity), ‖E z i‖ ≤ M) := by
  intro K P Disk path
  have hPath (A : SmoothConnection K) (i : Fin P.arity) : Continuous (path A i) :=
    joint_curve_coefficient P.tori A i
  have hDiskCompact : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hDiskEq : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    change (‖z‖ ≤ 1) ↔ z ∈ Metric.closedBall (0 : ℂ) 1
    simp only [Metric.mem_closedBall, dist_zero_right]
  have hDiskSet : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by rwa [hDiskEq]
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp hDiskSet
  have hDensity : ContinuousOn P.disk_density.density (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    have hSmooth := P.disk_density.smooth_at z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
    exact hSmooth.continuousAt.continuousWithinAt
  refine ⟨hPath, hDensity.comp_continuous continuous_subtype_val (fun z => ?_), ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  intro m A V B E
  have hAffine (p : (Fin m → ℝ) × Disk) (i : Fin P.arity) :
      path (affineConnection A V p.1) i p.2 =
        path A i p.2 + finitePathCombinationCLM (fun j : Fin m => path (V j) i p.2) p.1 :=
    curveCoefficientPath_affine (𝓡 3) A.1 (fun j => (V j).1) A.2.2 (fun j => (V j).2.2)
      (P.tori.curve i p.2.val) (P.tori.curve_smooth i p.2.val p.2.property) p.1
  have hB : Continuous B := by
    apply continuous_pi
    intro i
    have hEq : (fun p : (Fin m → ℝ) × Disk => B p i) =
        fun p => matrixMultiplicationPathCLM
          (path A i p.2 + ∑ j : Fin m, p.1 j • path (V j) i p.2) := by
      funext p
      change matrixMultiplicationPath (path (affineConnection A V p.1) i p.2) = _
      rw [hAffine, finitePathCombinationCLM_apply]
      rfl
    rw [hEq]
    apply matrixMultiplicationPathCLM.continuous.comp
    exact ((hPath A i).comp continuous_snd).add (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_fst).smul ((hPath (V j) i).comp continuous_snd))
  have hE : Continuous (fun z : Disk => E z) := by
    apply continuous_pi
    intro i
    exact ((ContinuousLinearMap.compL ℝ (Fin m → ℝ) MatrixTimePath MatrixCoefficientPath
      matrixMultiplicationPathCLM).continuous.comp
        (finite_path_combination_continuous (fun j => path (V j) i) (fun j => hPath (V j) i)))
  refine ⟨hB, hE, ?_⟩
  intro c₀ r hr
  have hC : IsCompact (Metric.closedBall c₀ r ×ˢ (Set.univ : Set Disk)) :=
    (isCompact_closedBall c₀ r).prod isCompact_univ
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn (f := B) hB.continuousOn
  obtain ⟨e, he⟩ := (isCompact_univ (X := Disk)).exists_bound_of_continuousOn (f := E) hE.continuousOn
  let M := max (max b e) 0 + 1
  have hm (a : ℝ) (ha : a ≤ max b e) : a ≤ M :=
    ha.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨M, by dsimp [M]; positivity, ?_, ?_⟩
  · intro c hc z i
    exact (norm_le_pi_norm (B (c, z)) i).trans
      ((hb (c, z) ⟨hc, Set.mem_univ z⟩).trans (hm b (le_max_left _ _)))
  · intro z i
    exact (norm_le_pi_norm (E z) i).trans
      ((he z (Set.mem_univ z)).trans (hm e (le_max_right _ _)))

#print axioms the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
