import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn

noncomputable section
open Set Function Filter Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

open private actual_orientation_evaluation_smoothAt
  physical_volume_coefficient_in_actual_axes native_ambient_inclusion_orientation_ne_zero axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineOrientation

/-- The fixed-anchor return of one fixed coordinate vector is a smooth actual
native tangent section on the chart source. No moving chart selector is used. -/
theorem same_fixed_anchored_coordinate_vector_is_smooth
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : Model 4,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,(trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ q v⟩ :
          TangentBundle (𝓡 4) (ASDGeometry.Complement G))) (extChartAt (𝓡 4) a).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  let t := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have hsub : (extChartAt (𝓡 4) a).source ⊆ t.baseSet := by
    simp only [t,TangentBundle.trivializationAt_baseSet,extChartAt_source,subset_refl]
  apply (t.contMDiffOn_section_iff (isOpen_extChartAt_source a) hsub).mpr
  apply contMDiffOn_const.congr
  intro q hq
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ t (hsub hq)]
  exact t.continuousLinearMapAt_symmL (R := ℝ) (hsub hq) v

/-- The actual orientation evaluated in any fixed anchored coordinate basis
is smooth on that chart. This does not assert continuity of preferred reads. -/
theorem same_fixed_anchored_coordinate_orientation_is_smooth
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ L : Model 4 ≃L[ℝ] Model 4,
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞
        (fun q => ASDGeometry.orientationForm G q (fun i : Fin 4 =>
          (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ q
            (L (EuclideanSpace.single i 1)))) (extChartAt (𝓡 4) a).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro L q hq
  let P := ASDGeometry.Complement G
  let A := Completion.Ambient disk
  let incl : P → A := Subtype.val
  let t := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  let e := fun (q : P) (i : Fin 4) => t.symmL ℝ q (L (EuclideanSpace.single i 1))
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞ incl := contMDiff_subtype_val
  have he (i : Fin 4) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,e x i⟩ : TangentBundle (𝓡 4) P)) q :=
    (same_fixed_anchored_coordinate_vector_is_smooth G a (L (EuclideanSpace.single i 1))).contMDiffAt
      ((isOpen_extChartAt_source a).mem_nhds hq)
  have hu (i : Fin 4) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨incl x,mfderiv (𝓡 4) (𝓡 4) incl x (e x i)⟩ :
        TangentBundle (𝓡 4) A)) q :=
    ((hi.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt).comp q (he i)
  have hρ := actual_orientation_evaluation_smoothAt G.ambientOrientation incl q
    (fun x i => mfderiv (𝓡 4) (𝓡 4) incl x (e x i)) hi.contMDiffAt hu
  exact hρ.contMDiffWithinAt

/-- The genuine affine derivative is exactly the same fixed-anchor tangent
return. This keeps the literal directions used by the original physical row. -/
theorem same_actual_affine_direction_is_its_anchored_return
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (L : Model 4 ≃L[ℝ] Model 4) (x v : Model 4),
    let c := extChartAt (𝓡 4) a
    let qMap := fun z : Model 4 => c.symm (c a + L z)
    c a + L x ∈ c.target →
      mfderiv (𝓡 4) (𝓡 4) qMap x v =
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ (qMap x) (L v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro L x v c qMap hx
  let t := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have hq : qMap x ∈ t.baseSet := by
    simpa only [qMap,t,c,TangentBundle.trivializationAt_baseSet,extChartAt_source]
      using c.map_target hx
  have h := actual_affine_chart_tangent_has_its_same_anchored_read a L x hx v
  have h' := congrArg (t.symmL ℝ (qMap x)) h
  rw [t.symmL_continuousLinearMapAt (R := ℝ) hq] at h'
  exact h'

/-- Positivity selected once at the center persists on a genuine neighborhood
for the exact inverse affine-chart directions of the original physical row. -/
theorem same_positive_affine_orientation_persists_near_its_center
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (L : Model 4 ≃L[ℝ] Model 4),
    let c := extChartAt (𝓡 4) a
    let qMap := fun z : Model 4 => c.symm (c a + L z)
    (0 < ASDGeometry.orientationForm G a (fun i : Fin 4 =>
      (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ a
        (L (EuclideanSpace.single i 1)))) →
    ∀ᶠ x in 𝓝 (0 : Model 4), c a + L x ∈ c.target ∧
      0 < ASDGeometry.orientationForm G (qMap x)
        (fun i : Fin 4 => mfderiv (𝓡 4) (𝓡 4) qMap x (EuclideanSpace.single i 1)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro L c qMap hp
  let t := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  let ρ := fun q => ASDGeometry.orientationForm G q
    (fun i : Fin 4 => t.symmL ℝ q (L (EuclideanSpace.single i 1)))
  have hq : qMap 0 = a := by
    simp only [qMap,map_zero,add_zero]
    exact c.left_inv (mem_extChartAt_source a)
  have ht : c a + L 0 ∈ c.target := by
    simpa only [map_zero,add_zero] using c.map_source (mem_extChartAt_source a)
  have hInv : ContinuousAt c.symm (c a + L 0) :=
    (continuousOn_extChartAt_symm a).continuousAt ((isOpen_extChartAt_target a).mem_nhds ht)
  have hcoord : Continuous (fun z : Model 4 => c a + L z) := continuous_const.add L.continuous
  have hqm : ContinuousAt qMap 0 :=
    ContinuousAt.comp (f := fun z : Model 4 => c a + L z) (g := c.symm)
      hInv hcoord.continuousAt
  have hρ : ContinuousAt ρ (qMap 0) := by
    rw [hq]
    exact (same_fixed_anchored_coordinate_orientation_is_smooth G a L).continuousOn.continuousAt
      ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  have hpos : 0 < ρ (qMap 0) := by simpa only [hq,ρ,t] using hp
  have hevent := (hρ.comp hqm).eventually (Ioi_mem_nhds hpos)
  have htarget := hcoord.continuousAt.eventually ((isOpen_extChartAt_target a).mem_nhds ht)
  filter_upwards [hevent,htarget] with x hx hxt
  refine ⟨hxt,?_⟩
  have hvec : (fun i : Fin 4 => mfderiv (𝓡 4) (𝓡 4) qMap x (EuclideanSpace.single i 1)) =
      (fun i : Fin 4 => t.symmL ℝ (qMap x) (L (EuclideanSpace.single i 1))) := by
    funext i
    exact same_actual_affine_direction_is_its_anchored_return G a L x _ hxt
  rw [hvec]
  exact hx

/-- The exact hOriented identity follows from positivity in the actual affine
axes and the same positive metric Gram. The Gram hypothesis is supplied by the
original local metric theorem; no frame measurability premise is introduced. -/
theorem same_positive_actual_affine_axes_give_the_literal_oriented_volume_identity
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (L : Model 4 ≃L[ℝ] Model 4) (x : Model 4),
    let c := extChartAt (𝓡 4) a
    let qMap := fun z : Model 4 => c.symm (c a + L z)
    let dir := fun i : Fin 4 => mfderiv (𝓡 4) (𝓡 4) qMap x (EuclideanSpace.single i 1)
    let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor (qMap x) (dir i) (dir j)
    let frameMat : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G (qMap x) (dir j)).ofLp i
    c a + L x ∈ c.target → gram.PosDef →
    0 < ASDGeometry.orientationForm G (qMap x) dir →
    ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det frameMat =
      Real.sqrt (Matrix.det gram) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro L x c qMap dir gram frameMat hx hGram hPos
  let t := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have hq : qMap x ∈ t.baseSet := by
    simpa only [qMap,t,c,TangentBundle.trivializationAt_baseSet,extChartAt_source]
      using c.map_target hx
  let e := L.trans (t.continuousLinearEquivAt ℝ (qMap x) hq).symm
  have he (i : Fin 4) : e (axis i) = dir i := by
    change (t.continuousLinearEquivAt ℝ (qMap x) hq).symm
      (L (EuclideanSpace.single i 1)) = _
    rw [t.symm_continuousLinearEquivAt_eq (R := ℝ) hq]
    exact (same_actual_affine_direction_is_its_anchored_return G a L x _ hx).symm
  have hPosDef : Matrix.PosDef (fun i j : Fin 4 =>
      g.tensor (qMap x) (e (axis i)) (e (axis j))) := by
    simpa only [he] using hGram
  have h := physical_volume_coefficient_in_actual_axes G g (qMap x) e hPosDef
    (native_ambient_inclusion_orientation_ne_zero G (qMap x))
  simp only [he] at h
  simpa [hPos] using h

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineOrientation
