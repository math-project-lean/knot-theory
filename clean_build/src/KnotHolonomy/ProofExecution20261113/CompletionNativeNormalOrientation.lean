import KnotHolonomy.ProofExecution20261113.CompletionNormalMetricSeam
import KnotHolonomy.Family.KnotNormalOrientation
import KnotHolonomy.Dots.Development.ImmersedCobordism.RadialChartOrientation
import KnotHolonomy.Dots.Development.ImmersedCobordism.CollarProductOrientation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.CompletionNativeNormalOrientation
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

def seamNativeOrientationRatio : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool), Circle × Completion.SeamTime d → ℝ :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p =>
      let s := CompletionNormalMetricSeam.seamSurface d side p
      let C := (trivializationAt (Model 2) (TangentSpace (𝓡 2)) s).continuousLinearEquivAt ℝ s
        (mem_baseSet_trivializationAt _ _ s)
      let t := fun i : Fin 2 => C.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)
      let N := CompletionNormalMetricSeam.seamNormalAmbient d side p
      G.ambientOrientation.topForm (Completion.surfaceMap d s)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 1),
          N (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          N (EuclideanSpace.basisFun (Fin 2) ℝ 1)] /
      G.surfaceOrientation.topForm s t

private theorem seamNativeOrientationRatio_whole_value :
    @seamNativeOrientationRatio = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p =>
        let s := CompletionNormalMetricSeam.seamSurface d side p
        let C := (trivializationAt (Model 2) (TangentSpace (𝓡 2)) s).continuousLinearEquivAt ℝ s
          (mem_baseSet_trivializationAt _ _ s)
        let t := fun i : Fin 2 => C.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)
        let N := CompletionNormalMetricSeam.seamNormalAmbient d side p
        G.ambientOrientation.topForm (Completion.surfaceMap d s)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 1),
            N (EuclideanSpace.basisFun (Fin 2) ℝ 0),
            N (EuclideanSpace.basisFun (Fin 2) ℝ 1)] /
        G.surfaceOrientation.topForm s t) := rfl

/-- The actual negative sample lies inside the original seam interval. -/
private def seamSampleTime {K : Representative} (d : ImmersedDisk K) : Completion.SeamTime d :=
  ⟨-globalCollarWidth d / 2, by
    change -globalCollarWidth d < -globalCollarWidth d / 2
    linarith [(globalCollarWidth_properties d).1]⟩

private theorem seamSampleTime_negative {K : Representative} (d : ImmersedDisk K) :
    (seamSampleTime d : ℝ) < 0 := by
  change -globalCollarWidth d / 2 < 0
  linarith [(globalCollarWidth_properties d).1]

/-- Sign transport on a preconnected set, for subsequent application to the
actual seam-time ratio. This is not itself the ratio positivity claim. -/
private theorem positive_on_preconnected_of_nonzero {X : Type*} [TopologicalSpace X]
    (s : Set X) (f : X → ℝ) (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (hn : ∀ x ∈ s, f x ≠ 0) {a : X} (ha : a ∈ s) (hpos : 0 < f a)
    {b : X} (hb : b ∈ s) : 0 < f b := by
  by_contra h
  have hbneg : f b < 0 := lt_of_le_of_ne (le_of_not_gt h) (hn b hb)
  have hz : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hbneg, le_of_lt hpos⟩
  obtain ⟨x, hx, he⟩ := hs.intermediate_value hb ha hf hz
  exact hn x hx he

/-- Two top-degree alternating forms change by the same determinant under a
basis change. The subsequent application must build the numerator form from the
actual derivative and normal vectors. -/
private theorem alternating_ratio_basis_independent {V : Type*} [AddCommGroup V]
    [Module ℝ V] (e e' : Basis (Fin 2) ℝ V)
    (f g : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (hg : g ≠ 0) :
    f e' / g e' = f e / g e := by
  have hg0 : g e ≠ 0 := (AlternatingMap.map_basis_ne_zero_iff e g).2 hg
  have hd : e.det e' ≠ 0 := (e.isUnit_det e').ne_zero
  have hf' : f e' = f e * e.det e' := by
    conv_lhs => rw [f.eq_smul_basis_det e]
    rfl
  have hg' : g e' = g e * e.det e' := by
    conv_lhs => rw [g.eq_smul_basis_det e]
    rfl
  rw [hf', hg']
  field_simp <;> ring

/-- The first two arguments of this surface form are exactly the original
surface columns; the final two ambient columns remain the supplied normals. -/
private def normalContraction {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] W) (n0 n1 : W) :
    V [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  (((omega.domDomCongr ((Equiv.swap (0 : Fin 4) 2).trans
      (Equiv.swap (1 : Fin 4) 3))).curryLeft n0).curryLeft n1).compLinearMap L

private theorem normalContraction_apply {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] W) (n0 n1 : W)
    (v : Fin 2 → V) :
    normalContraction omega L n0 n1 v = omega ![L (v 0), L (v 1), n0, n1] := by
  simp only [normalContraction, AlternatingMap.compLinearMap_apply,
    AlternatingMap.curryLeft_apply_apply, AlternatingMap.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> simp [Equiv.trans_apply, Equiv.swap_apply_def]

private theorem continuousTopForm_basis_ne_zero {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (e : Basis (Fin n) ℝ V)
    (f : V [⋀^Fin n]→L[ℝ] ℝ) (hf : f ≠ 0) : f e ≠ 0 := by
  have h : f.toAlternatingMap ≠ 0 := by
    intro hz
    apply hf
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    simpa using hz
  exact (AlternatingMap.map_basis_ne_zero_iff e f.toAlternatingMap).2 h

/-- The proportionality also holds for an arbitrary frame, with no
independence premise on the frame. -/
private theorem alternating_frame_proportional {V : Type*} [AddCommGroup V]
    [Module ℝ V] (e : Basis (Fin 2) ℝ V)
    (f g : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (v : Fin 2 → V) :
    f v * g e = f e * g v := by
  have hf : f v = f e * e.det v := by
    conv_lhs => rw [f.eq_smul_basis_det e]
    rfl
  have hg : g v = g e * e.det v := by
    conv_lhs => rw [g.eq_smul_basis_det e]
    rfl
  rw [hf, hg]
  ring

/-- The literal selector in the ratio is a basis, so the actual surface
orientation evaluates nontrivially on it. -/
private theorem selected_surface_topForm_ne_zero : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      let s := CompletionNormalMetricSeam.seamSurface d side p;
      let C := (trivializationAt (Model 2) (TangentSpace (𝓡 2)) s).continuousLinearEquivAt ℝ s
        (mem_baseSet_trivializationAt _ _ s);
      G.surfaceOrientation.topForm s
        (fun i : Fin 2 => C.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)) ≠ 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  let s := CompletionNormalMetricSeam.seamSurface d side p
  let C := (trivializationAt (Model 2) (TangentSpace (𝓡 2)) s).continuousLinearEquivAt ℝ s
    (mem_baseSet_trivializationAt _ _ s)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map C.symm.toLinearEquiv
  have hb := continuousTopForm_basis_ne_zero b (G.surfaceOrientation.topForm s)
    (G.surfaceOrientation.nonvanishing s)
  simpa [b, C, s, G, Module.Basis.coe_map, Function.comp_def] using hb

/-- The literal ratio computes the ambient orientation on every actual
surface frame, including frames that were not used to select the ratio. -/
private theorem seam_ratio_frame_identity : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d)
      (t : Fin 2 → TangentSpace (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side p)),
      let s := CompletionNormalMetricSeam.seamSurface d side p;
      let N := CompletionNormalMetricSeam.seamNormalAmbient d side p;
      seamNativeOrientationRatio d side p * G.surfaceOrientation.topForm s t =
        G.ambientOrientation.topForm (Completion.surfaceMap d s)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 1),
            N (EuclideanSpace.basisFun (Fin 2) ℝ 0),
            N (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p t
  let s := CompletionNormalMetricSeam.seamSurface d side p
  let C := (trivializationAt (Model 2) (TangentSpace (𝓡 2)) s).continuousLinearEquivAt ℝ s
    (mem_baseSet_trivializationAt _ _ s)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map C.symm.toLinearEquiv
  let N := CompletionNormalMetricSeam.seamNormalAmbient d side p
  let f := normalContraction (G.ambientOrientation.topForm (Completion.surfaceMap d s)).toAlternatingMap
    (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s).toLinearMap
    (N (EuclideanSpace.basisFun (Fin 2) ℝ 0)) (N (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  let g := (G.surfaceOrientation.topForm s).toAlternatingMap
  have hp := alternating_frame_proportional b f g t
  have hden : g b ≠ 0 := continuousTopForm_basis_ne_zero b (G.surfaceOrientation.topForm s)
    (G.surfaceOrientation.nonvanishing s)
  have he : seamNativeOrientationRatio d side p = f b / g b := by
    simp [seamNativeOrientationRatio, f, g, b, C, s, G, N,
      normalContraction_apply, Module.Basis.coe_map, Function.comp_def]
  rw [he]
  have hg : g t = G.surfaceOrientation.topForm s t := rfl
  have hf : f t = G.ambientOrientation.topForm (Completion.surfaceMap d s)
      ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 0),
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 1),
        N (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        N (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
    exact normalContraction_apply _ _ _ _ _
  rw [← hg, ← hf]
  field_simp
  nlinarith [hp]

/-- Once the actual ratio's continuity, nonvanishing, and seed positivity
are established, the original connected seam interval transports the sign. -/
private theorem seam_time_sign_transport {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle)
    (hc : Continuous (fun t : Completion.SeamTime d => seamNativeOrientationRatio d side (z,t)))
    (hn : ∀ t : Completion.SeamTime d, seamNativeOrientationRatio d side (z,t) ≠ 0)
    (hs : 0 < seamNativeOrientationRatio d side (z, seamSampleTime d)) :
    ∀ t : Completion.SeamTime d, 0 < seamNativeOrientationRatio d side (z,t) := by
  letI : PreconnectedSpace (Completion.SeamTime d) := by
    change PreconnectedSpace (Set.Ioi (-globalCollarWidth d))
    exact Subtype.preconnectedSpace isPreconnected_Ioi
  intro t
  exact positive_on_preconnected_of_nonzero Set.univ
    (fun t : Completion.SeamTime d => seamNativeOrientationRatio d side (z,t))
    isPreconnected_univ hc.continuousOn (by simpa using hn)
    (Set.mem_univ _) hs (Set.mem_univ _)

/-- Positivity of the actual ratio acts on every positive surface frame. -/
private theorem seam_frame_positive_of_ratio_positive : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d)
      (t : Fin 2 → TangentSpace (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side p)),
      0 < seamNativeOrientationRatio d side p →
      0 < G.surfaceOrientation.topForm (CompletionNormalMetricSeam.seamSurface d side p) t →
      0 < G.ambientOrientation.topForm
        (Completion.surfaceMap d (CompletionNormalMetricSeam.seamSurface d side p))
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
              (CompletionNormalMetricSeam.seamSurface d side p) (t 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
              (CompletionNormalMetricSeam.seamSurface d side p) (t 1),
            CompletionNormalMetricSeam.seamNormalAmbient d side p (EuclideanSpace.basisFun (Fin 2) ℝ 0),
            CompletionNormalMetricSeam.seamNormalAmbient d side p (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p t hr ht
  rw [← seam_ratio_frame_identity d side p t]
  exact mul_pos hr ht

/-- Exact positive-time transport of the literal normal derivative, before
passing to the quotient. -/
private theorem seamNormalAmbient_positive : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      Eq.mp (congrArg (fun s : Completion.Surface d => (Model 2) →L[ℝ]
        TangentSpace (𝓡 4) (Completion.surfaceMap d s))
        (CompletionNormalMetricSeam.seamSurface_positive d side p))
        (CompletionNormalMetricSeam.seamNormalAmbient d side
          (p.1, CompletionNormalMetricSeam.positiveToSeam d p.2)) =
      CompletionNativeEndNormalMetric.endNormalAmbient d side p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  have hgeneric : ∀ (s t : Completion.Surface d) (e : s = t)
      (f g : Model 2 → Completion.Ambient d), f = g →
      ∀ (hf : f 0 = Completion.surfaceMap d s) (hg : g 0 = Completion.surfaceMap d t),
      Eq.mp (congrArg (fun z : Completion.Surface d => (Model 2) →L[ℝ]
        TangentSpace (𝓡 4) (Completion.surfaceMap d z)) e)
        (Eq.mp (congrArg (fun x : Completion.Ambient d => (Model 2) →L[ℝ] TangentSpace (𝓡 4) x) hf)
          (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) f 0)) =
      Eq.mp (congrArg (fun x : Completion.Ambient d => (Model 2) →L[ℝ] TangentSpace (𝓡 4) x) hg)
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) g 0) := by
    intro s t e f g hfg hf hg
    cases e
    subst g
    rfl
  exact hgeneric _ _ (CompletionNormalMetricSeam.seamSurface_positive d side p) _ _
    (CompletionNormalMetricSeam.seamDiskMap_positive d side p)
    (CompletionNormalMetricSeam.seamDiskMap_zero d side _)
    (CompletionNativeEndNormalMetric.endDiskMap_zero d side p)

/-- A tangent pair and a quotient-independent normal pair form an
independent four-tuple. The actual quotient and derivative must still be supplied. -/
private theorem independent_tangent_normal {V Q : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Q] [Module ℝ Q] (q : V →ₗ[ℝ] Q) (u v : Fin 2 → V)
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ (fun i => q (v i)))
    (hq : ∀ i, q (u i) = 0) : LinearIndependent ℝ ![u 0, u 1, v 0, v 1] := by
  rw [Fintype.linearIndependent_iff] at hu hv ⊢
  intro c hc i
  have hqv : c 2 • q (v 0) + c 3 • q (v 1) = 0 := by
    have h := congrArg q hc
    simpa [Fin.sum_univ_succ, hq] using h
  have hv' := hv ![c 2, c 3] (by simpa [Fin.sum_univ_succ] using hqv)
  have hc2 : c 2 = 0 := by simpa using hv' 0
  have hc3 : c 3 = 0 := by simpa using hv' 1
  have hu' := hu ![c 0, c 1] (by simpa [Fin.sum_univ_succ, hc2, hc3] using hc)
  have hc0 : c 0 = 0 := by simpa using hu' 0
  have hc1 : c 1 = 0 := by simpa using hu' 1
  fin_cases i <;> assumption

/-- The ambient numerator is nonzero on the actual selected tangent basis
and the literal native normal columns. -/
private theorem selected_ambient_topForm_ne_zero : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      let s := CompletionNormalMetricSeam.seamSurface d side p;
      let C := (trivializationAt (Model 2) (TangentSpace (𝓡 2)) s).continuousLinearEquivAt ℝ s
        (mem_baseSet_trivializationAt _ _ s);
      let t := fun i : Fin 2 => C.symm (EuclideanSpace.basisFun (Fin 2) ℝ i);
      let N := CompletionNormalMetricSeam.seamNormalAmbient d side p;
      G.ambientOrientation.topForm (Completion.surfaceMap d s)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 1),
          N (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          N (EuclideanSpace.basisFun (Fin 2) ℝ 1)] ≠ 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  let s := CompletionNormalMetricSeam.seamSurface d side p
  let C := (trivializationAt (Model 2) (TangentSpace (𝓡 2)) s).continuousLinearEquivAt ℝ s
    (mem_baseSet_trivializationAt _ _ s)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map C.symm.toLinearEquiv
  let D := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s
  let N := CompletionNormalMetricSeam.seamNormalAmbient d side p
  let P := CompletionNormalQuotientTransport.completedTangentImage d s
  let q := P.mkQ
  let u := fun i : Fin 2 => D (b i)
  let v := fun i : Fin 2 => N (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hu : LinearIndependent ℝ u := by
    simpa [u, Function.comp_def] using b.linearIndependent.map' D.toLinearMap
      (LinearMap.ker_eq_bot.mpr (G.surfaceEmbedding.isImmersion.mfderiv_injective (by simp) s))
  have hv : LinearIndependent ℝ (fun i => q (v i)) := by
    have h := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map'
      (CompletionNormalMetricSeam.seamNormalLift d side p).toLinearMap
      (LinearMap.ker_eq_bot.mpr (CompletionNormalMetricSeam.seamNormalLift_bijective d side p).1)
    simpa [q, P, v, N, s, CompletionNormalMetricSeam.seamNormalLift, Function.comp_def] using h
  have hq : ∀ i, q (u i) = 0 := by
    intro i
    change P.mkQ (D (b i)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨b i, rfl⟩
  have hi := independent_tangent_normal q u v hu hv hq
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace (𝓡 4) (Completion.surfaceMap d s)) := by
    change Fintype.card (Fin 4) = Module.finrank ℝ (Model 4)
    simpa [Model] using (@finrank_euclideanSpace_fin ℝ _ 4).symm
  let b4 := basisOfLinearIndependentOfCardEqFinrank hi hcard
  have hb4 := continuousTopForm_basis_ne_zero b4 (G.ambientOrientation.topForm (Completion.surfaceMap d s))
    (G.ambientOrientation.nonvanishing (Completion.surfaceMap d s))
  simpa [b4, u, v, D, N, b, C, s, G, Module.Basis.coe_map, Function.comp_def] using hb4

theorem seamNativeOrientationRatio_nonzero : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      seamNativeOrientationRatio d side p ≠ 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  unfold seamNativeOrientationRatio
  exact div_ne_zero (selected_ambient_topForm_ne_zero d side p)
    (selected_surface_topForm_ne_zero d side p)

/-- The actual native end follows from positivity of the ratio at the
corresponding positive seam time. -/
private theorem nativeEnd_frame_positive_of_ratio : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      0 < seamNativeOrientationRatio d side (p.1, CompletionNormalMetricSeam.positiveToSeam d p.2) →
      ∀ (t : Fin 2 → TangentSpace (𝓡 2) (CompletionNativeEndNormalMetric.endSurface d side p)),
      0 < G.surfaceOrientation.topForm (CompletionNativeEndNormalMetric.endSurface d side p) t →
      0 < G.ambientOrientation.topForm
        (Completion.surfaceMap d (CompletionNativeEndNormalMetric.endSurface d side p))
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
              (CompletionNativeEndNormalMetric.endSurface d side p) (t 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
              (CompletionNativeEndNormalMetric.endSurface d side p) (t 1),
            CompletionNativeEndNormalMetric.endNormalAmbient d side p (EuclideanSpace.basisFun (Fin 2) ℝ 0),
            CompletionNativeEndNormalMetric.endNormalAmbient d side p (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p hr
  have hgeneric : ∀ (s t : Completion.Surface d) (e : s = t)
      (n : (Model 2) →L[ℝ] TangentSpace (𝓡 4) (Completion.surfaceMap d s))
      (n' : (Model 2) →L[ℝ] TangentSpace (𝓡 4) (Completion.surfaceMap d t)),
      Eq.mp (congrArg (fun z : Completion.Surface d => (Model 2) →L[ℝ]
        TangentSpace (𝓡 4) (Completion.surfaceMap d z)) e) n = n' →
      (∀ u : Fin 2 → TangentSpace (𝓡 2) s,
        0 < G.surfaceOrientation.topForm s u →
        0 < G.ambientOrientation.topForm (Completion.surfaceMap d s)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (u 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (u 1),
            n (EuclideanSpace.basisFun (Fin 2) ℝ 0), n (EuclideanSpace.basisFun (Fin 2) ℝ 1)]) →
      ∀ u : Fin 2 → TangentSpace (𝓡 2) t,
        0 < G.surfaceOrientation.topForm t u →
        0 < G.ambientOrientation.topForm (Completion.surfaceMap d t)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) t (u 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) t (u 1),
            n' (EuclideanSpace.basisFun (Fin 2) ℝ 0), n' (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
    intro s t e n n' hn h
    cases e
    cases hn
    exact h
  apply hgeneric _ _ (CompletionNormalMetricSeam.seamSurface_positive d side p) _ _
    (seamNormalAmbient_positive d side p)
  intro t ht
  exact seam_frame_positive_of_ratio_positive d side _ t hr ht

/-- A frame chosen separately at every point need only give continuous
numerator and denominator at the one time under consideration. This criterion
does not assert a global smooth frame. -/
private theorem ratio_continuousAt_of_frame : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle) (t₀ : Completion.SeamTime d)
      (u : ∀ t : Completion.SeamTime d,
        Fin 2 → TangentSpace (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side (z,t))),
      let A := fun t => G.ambientOrientation.topForm
        (Completion.surfaceMap d (CompletionNormalMetricSeam.seamSurface d side (z,t)))
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
            (CompletionNormalMetricSeam.seamSurface d side (z,t)) (u t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
            (CompletionNormalMetricSeam.seamSurface d side (z,t)) (u t 1),
          CompletionNormalMetricSeam.seamNormalAmbient d side (z,t) (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          CompletionNormalMetricSeam.seamNormalAmbient d side (z,t) (EuclideanSpace.basisFun (Fin 2) ℝ 1)];
      let B := fun t => G.surfaceOrientation.topForm
        (CompletionNormalMetricSeam.seamSurface d side (z,t)) (u t);
      (∀ t, B t ≠ 0) → ContinuousAt A t₀ → ContinuousAt B t₀ →
      ContinuousAt (fun t => seamNativeOrientationRatio d side (z,t)) t₀ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z t₀ u hn ha hb
  have heq : (fun t : Completion.SeamTime d => seamNativeOrientationRatio d side (z,t)) =
      (fun t => G.ambientOrientation.topForm
        (Completion.surfaceMap d (CompletionNormalMetricSeam.seamSurface d side (z,t)))
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
            (CompletionNormalMetricSeam.seamSurface d side (z,t)) (u t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
            (CompletionNormalMetricSeam.seamSurface d side (z,t)) (u t 1),
          CompletionNormalMetricSeam.seamNormalAmbient d side (z,t) (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          CompletionNormalMetricSeam.seamNormalAmbient d side (z,t) (EuclideanSpace.basisFun (Fin 2) ℝ 1)] /
        G.surfaceOrientation.topForm (CompletionNormalMetricSeam.seamSurface d side (z,t)) (u t)) := by
    funext t
    apply (eq_div_iff (hn t)).2
    exact seam_ratio_frame_identity d side (z,t) (u t)
  rw [heq]
  exact ha.div hb (hn t₀)

/-- In any fixed tangent basis, top-form evaluation is its basis
coefficient times the determinant of the actual vectors. -/
private theorem continuousTopForm_apply_basis_det {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (b : Basis (Fin n) ℝ V)
    (f : V [⋀^Fin n]→L[ℝ] ℝ) (u : Fin n → V) :
    f u = f b * b.det u := by
  have h := f.toAlternatingMap.eq_smul_basis_det b
  have hv := congrArg (fun a : V [⋀^Fin n]→ₗ[ℝ] ℝ => a u) h
  exact hv

set_option backward.isDefEq.respectTransparency false in
/-- On the actual extended-chart target, the B104 chartFrame is a
linearly independent family. -/
private theorem chartFrame_linearIndependent {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (a : M) (x : Model n) (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    LinearIndependent ℝ (chartFrame a x) := by
  have hinv0 := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hx).injective
  have hinv : Function.Injective (mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x) := by
    simpa [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] using hinv0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
  change LinearIndependent ℝ (fun i : Fin n =>
    mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin n) ℝ i)))
  simpa [b, Module.Basis.coe_map, Function.comp_def] using b.linearIndependent.map'
    (mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x).toLinearMap
    (LinearMap.ker_eq_bot.mpr hinv)

/-- The actual chartFrame packaged as a basis on the chart target. -/
private def chartFrameBasis {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (a : M) (x : Model n) (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    Basis (Fin n) ℝ (TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm x)) :=
  basisOfLinearIndependentOfCardEqFinrank' (chartFrame a x) (chartFrame_linearIndependent a x hx) (by
    change Fintype.card (Fin n) = Module.finrank ℝ (Model n)
    simpa [Model] using (@finrank_euclideanSpace_fin ℝ _ n).symm)

private theorem chartFrameBasis_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (a : M) (x : Model n) (hx : x ∈ (extChartAt (𝓡 n) a).target) (i : Fin n) :
    chartFrameBasis a x hx i = chartFrame a x i := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (chartFrame a x) _ _) i

/-- The original smooth-orientation coefficient is locally continuous on
the actual extended-chart target. -/
private theorem orientation_chart_coefficient_continuousAt {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (O : SmoothOrientation (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    ContinuousAt (fun y => O.topForm ((extChartAt (𝓡 n) a).symm y) (chartFrame a y)) x := by
  exact (O.coefficients_smooth a).continuousOn.continuousAt
    ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hx)

/-- The original radial determinant has the prescribed signs for every
positive actual radius, not merely at the boundary radius. -/
private theorem radial_jacobian_signs (K : Representative) (z : Circle) (a : ℝ) (ha : 0 < a) :
    0 < LinearMap.det (fderiv ℝ (radialAmbient K z a 1) 0).toLinearMap ∧
    LinearMap.det (fderiv ℝ (radialAmbient K z a (-1)) 0).toLinearMap < 0 := by
  have hs : 0 < ‖KnotHolonomy.Family.KnotNormalFrame.angularTangent K z‖ :=
    norm_pos_iff.mpr (KnotHolonomy.Family.KnotNormalFrame.angularTangent_ne_zero K z)
  have hp : 0 < a ^ 3 * ‖KnotHolonomy.Family.KnotNormalFrame.angularTangent K z‖ :=
    mul_pos (pow_pos ha 3) hs
  rw [radialAmbient_jacobian, radialAmbient_jacobian]
  constructor <;> nlinarith

private theorem orientation_chart_coefficient_ne_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (O : SmoothOrientation (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    O.topForm ((extChartAt (𝓡 n) a).symm x) (chartFrame a x) ≠ 0 := by
  have h := continuousTopForm_basis_ne_zero (chartFrameBasis a x hx)
    (O.topForm ((extChartAt (𝓡 n) a).symm x)) (O.nonvanishing _)
  have he : (chartFrameBasis a x hx : Fin n → _) = chartFrame a x := by
    funext i
    exact chartFrameBasis_apply a x hx i
  simpa only [he] using h

/-- The B104 chartFrame transported to its original point. -/
private def chartFrameAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (a y : M) (hy : y ∈ (extChartAt (𝓡 n) a).source) :
    Fin n → TangentSpace (𝓡 n) y :=
  fun i => Eq.mp (congrArg (TangentSpace (𝓡 n)) ((extChartAt (𝓡 n) a).left_inv hy))
    (chartFrame a ((extChartAt (𝓡 n) a) y) i)

private theorem orientation_chartFrameAt_eq {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M]
    (O : SmoothOrientation (n := n) M) (a y : M)
    (hy : y ∈ (extChartAt (𝓡 n) a).source) :
    O.topForm y (chartFrameAt a y hy) =
      O.topForm ((extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) y))
        (chartFrame a ((extChartAt (𝓡 n) a) y)) := by
  have hg : ∀ (x y : M) (e : x = y) (u : Fin n → TangentSpace (𝓡 n) x),
      O.topForm y (fun i => Eq.mp (congrArg (TangentSpace (𝓡 n)) e) (u i)) = O.topForm x u := by
    intro x y e u
    cases e
    rfl
  exact hg _ _ ((extChartAt (𝓡 n) a).left_inv hy) _

private theorem orientation_chartFrameAt_ne_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (O : SmoothOrientation (n := n) M) (a y : M)
    (hy : y ∈ (extChartAt (𝓡 n) a).source) : O.topForm y (chartFrameAt a y hy) ≠ 0 := by
  rw [orientation_chartFrameAt_eq]
  exact orientation_chart_coefficient_ne_zero O a _ ((extChartAt (𝓡 n) a).map_source hy)

/-- A pointwise basis agreeing with one fixed chart near its center. Its
fallback may vary discontinuously; only the local branch is used. -/
private def patchedChartFrame {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (a y : M) : Fin n → TangentSpace (𝓡 n) y :=
  if hy : y ∈ (extChartAt (𝓡 n) a).source then chartFrameAt a y hy
  else chartFrameAt y y (mem_extChartAt_source (I := 𝓡 n) y)

private theorem patchedChartFrame_nonzero {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (O : SmoothOrientation (n := n) M) (a y : M) :
    O.topForm y (patchedChartFrame a y) ≠ 0 := by
  unfold patchedChartFrame
  split <;> exact orientation_chartFrameAt_ne_zero O _ _ _

/-- Along a continuous path through the chart, its surface coefficient is
continuous at the base time. -/
private theorem patchedChartFrame_eval_continuousAt {n : ℕ} {M X : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace X] (O : SmoothOrientation (n := n) M) (a : M)
    (s : X → M) (t₀ : X) (hs : ContinuousAt s t₀)
    (ha : s t₀ ∈ (extChartAt (𝓡 n) a).source) :
    ContinuousAt (fun t => O.topForm (s t) (patchedChartFrame a (s t))) t₀ := by
  let e := extChartAt (𝓡 n) a
  have he : ContinuousAt e (s t₀) :=
    continuousAt_extChartAt' ha
  have hc0 := orientation_chart_coefficient_continuousAt O a _ (e.map_source ha)
  have hc1 := hc0.comp he
  have hc : ContinuousAt (fun t => O.topForm (e.symm (e (s t))) (chartFrame a (e (s t)))) t₀ :=
    hc1.comp hs
  apply hc.congr_of_eventuallyEq
  have hmem : ∀ᶠ t in 𝓝 t₀, s t ∈ e.source :=
    hs ((isOpen_extChartAt_source (I := 𝓡 n) a).mem_nhds ha)
  filter_upwards [hmem] with t ht
  have ht' : s t ∈ (extChartAt (𝓡 n) a).source := ht
  simp only [patchedChartFrame, dif_pos ht']
  exact orientation_chartFrameAt_eq O a (s t) ht'

/-- The actual seam surface supplies the denominator side of the local
continuity criterion using the chart centered at the current point. -/
private theorem seam_patched_frame_denominator : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle) (t₀ : Completion.SeamTime d),
      let s := fun t : Completion.SeamTime d => CompletionNormalMetricSeam.seamSurface d side (z,t);
      let u := fun t => patchedChartFrame (s t₀) (s t);
      (∀ t, G.surfaceOrientation.topForm (s t) (u t) ≠ 0) ∧
      ContinuousAt (fun t => G.surfaceOrientation.topForm (s t) (u t)) t₀ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z t₀
  let s := fun t : Completion.SeamTime d => CompletionNormalMetricSeam.seamSurface d side (z,t)
  have hs : Continuous s := (CompletionNormalMetricSeam.seamSurface_smooth d side).continuous.comp
    (continuous_const.prodMk continuous_id)
  constructor
  · intro t
    exact patchedChartFrame_nonzero G.surfaceOrientation (s t₀) (s t)
  · exact patchedChartFrame_eval_continuousAt G.surfaceOrientation (s t₀) s t₀ hs.continuousAt
      (mem_extChartAt_source (I := 𝓡 2) (s t₀))

set_option backward.isDefEq.respectTransparency false in
/-- The transported chart frame is the inverse tangent-bundle
trivialization applied to the standard coordinate basis. -/
private theorem chartFrameAt_eq_symmL {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (a y : M) (hy : y ∈ (extChartAt (𝓡 n) a).source) (i : Fin n) :
    chartFrameAt a y hy i =
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ y
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have h := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := a) (x := y) (by simpa using hy)
  have hv := congrArg (fun L => L (EuclideanSpace.basisFun (Fin n) ℝ i)) h
  have hcast : ∀ (x y : M) (h : x = y) (v : TangentSpace (𝓡 n) x),
      Eq.mp (congrArg (TangentSpace (𝓡 n)) h) v = v := by
    intro x y h v
    cases h
    rfl
  simp only [chartFrameAt, chartFrame, hcast]
  change mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm
    ((extChartAt (𝓡 n) a) y) (EuclideanSpace.basisFun (Fin n) ℝ i) = _
  convert! hv.symm using 1 <;> simp [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] <;> rfl

/-- Along a continuous path, each patched frame column is continuous in
the genuine tangent bundle at the chart center. -/
private theorem patchedChartFrame_total_continuousAt {n : ℕ} {M X : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace X] (s : X → M) (t₀ : X) (hs : ContinuousAt s t₀) (i : Fin n) :
    ContinuousAt (fun t => Bundle.TotalSpace.mk' (Model n) (s t)
      (patchedChartFrame (s t₀) (s t) i)) t₀ := by
  let a := s t₀
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  apply (FiberBundle.continuousAt_totalSpace (Model n) _).2
  refine ⟨hs, ?_⟩
  have ha : a ∈ (extChartAt (𝓡 n) a).source := mem_extChartAt_source a
  have hmem : ∀ᶠ t in 𝓝 t₀, s t ∈ (extChartAt (𝓡 n) a).source :=
    hs ((isOpen_extChartAt_source (I := 𝓡 n) a).mem_nhds ha)
  apply continuousAt_const.congr_of_eventuallyEq
  filter_upwards [hmem] with t ht
  have hb : s t ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using ht
  change (e ⟨s t, patchedChartFrame a (s t) i⟩).2 = _
  rw [show patchedChartFrame a (s t) = chartFrameAt a (s t) ht by
    unfold patchedChartFrame
    exact dif_pos ht]
  rw [chartFrameAt_eq_symmL]
  change (e ⟨s t, e.symmL ℝ (s t) (EuclideanSpace.basisFun (Fin n) ℝ i)⟩).2 = _
  rw [Trivialization.symmL_apply e hb]
  simpa using congrArg Prod.snd
    (e.apply_mk_symm hb (EuclideanSpace.basisFun (Fin n) ℝ i))

/-- Each literal B150 normal column is continuous in the actual ambient
tangent bundle along the seam. -/
private theorem seam_normal_total_continuous : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle) (v : Model 2),
      Continuous (fun t : Completion.SeamTime d => Bundle.TotalSpace.mk' (Model 4)
        (Completion.surfaceMap d (CompletionNormalMetricSeam.seamSurface d side (z,t)))
        (CompletionNormalMetricSeam.seamNormalAmbient d side (z,t) v)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z v
  have hinput : Continuous (fun t : Completion.SeamTime d => ((z,t),v)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hp := (CompletionNormalMetricSeam.seamNormalAmbientTotal_smooth d side).continuous.comp hinput
  have hl := (Pullback.continuous_lift (Model 4) (TangentSpace (𝓡 4)) (CompletionNormalQuotientTopology.normalBaseMap d)).comp hp
  convert hl using 1
  funext t
  rfl

/-- The two actual surface derivative columns are continuous tangent-bundle
paths near the chosen seam time. -/
private theorem seam_surface_derivative_total_continuousAt : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle) (t₀ : Completion.SeamTime d) (i : Fin 2),
      let s := fun t : Completion.SeamTime d => CompletionNormalMetricSeam.seamSurface d side (z,t);
      ContinuousAt (fun t => Bundle.TotalSpace.mk' (Model 4) (Completion.surfaceMap d (s t))
        (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) (s t)
          (patchedChartFrame (s t₀) (s t) i))) t₀ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z t₀ i
  let s := fun t : Completion.SeamTime d => CompletionNormalMetricSeam.seamSurface d side (z,t)
  have hs : Continuous s := (CompletionNormalMetricSeam.seamSurface_smooth d side).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hu := patchedChartFrame_total_continuousAt s t₀ hs.continuousAt i
  have hm : Continuous (tangentMap (𝓡 2) (𝓡 4) (Completion.surfaceMap d)) :=
    (G.surfaceEmbedding.contMDiff.contMDiff_tangentMap (m := 1) (by simp)).continuous
  convert hm.continuousAt.comp hu using 1
  funext t
  rfl

/-- In the actual tangent trivialization the orientation evaluates as its
chart coefficient times the determinant of the vector coordinates. -/
private theorem orientation_eval_chart_coordinates {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (O : SmoothOrientation (n := n) M) (a y : M)
    (hy : y ∈ (extChartAt (𝓡 n) a).source) (u : Fin n → TangentSpace (𝓡 n) y) :
    O.topForm y u = O.topForm y (chartFrameAt a y hy) *
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        (fun i => ((trivializationAt (Model n) (TangentSpace (𝓡 n)) a) ⟨y, u i⟩).2) := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hb : y ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hy
  let C := e.continuousLinearEquivAt ℝ y hb
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map C.symm.toLinearEquiv
  have hbasis : (b : Fin n → TangentSpace (𝓡 n) y) = chartFrameAt a y hy := by
    funext i
    rw [chartFrameAt_eq_symmL]
    change C.symm (EuclideanSpace.basisFun (Fin n) ℝ i) = e.symmL ℝ y _
    exact congrFun (e.symm_continuousLinearEquivAt_eq hb) _
  have h := continuousTopForm_apply_basis_det b (O.topForm y) u
  rw [hbasis] at h
  have hd : b.det u = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i => (e ⟨y, u i⟩).2) := by
    dsimp only [b]
    rw [Module.Basis.det_map]
    congr 1
  rw [hd] at h
  exact h

/-- The determinant of finitely many actual Euclidean coordinate columns is
continuous in those columns. -/
private theorem modelBasisDet_continuous (n : ℕ) :
    Continuous (fun v : Fin n → Model n => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hm : Continuous (fun v : Fin n → Model n => b.toMatrix v) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hentry : Continuous (fun v : Fin n → Model n =>
        (PiLp.proj 2 (fun _ : Fin n => ℝ) i : Model n →L[ℝ] ℝ) (v j)) :=
      (PiLp.proj 2 (fun _ : Fin n => ℝ) i : Model n →L[ℝ] ℝ).continuous.comp (continuous_apply j)
    simpa only [Basis.toMatrix_apply, Basis.coord_apply, EuclideanSpace.basisFun_repr,
      PiLp.proj_apply, OrthonormalBasis.coe_toBasis_repr_apply, b] using hentry
  have hd : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
    Continuous.matrix_det continuous_id
  simpa only [Basis.det_apply, Function.comp_def, b] using hd.comp hm

/-- An original smooth orientation evaluates continuously on finitely many
continuous tangent-bundle columns over a common continuous path. -/
private theorem orientation_eval_total_continuousAt {n : ℕ} {M X : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace X] (O : SmoothOrientation (n := n) M) (s : X → M) (t₀ : X)
    (u : ∀ t, Fin n → TangentSpace (𝓡 n) (s t)) (hs : ContinuousAt s t₀)
    (hu : ∀ i, ContinuousAt (fun t => Bundle.TotalSpace.mk' (Model n) (s t) (u t i)) t₀) :
    ContinuousAt (fun t => O.topForm (s t) (u t)) t₀ := by
  let a := s t₀
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  let c := fun t i => (e ⟨s t, u t i⟩).2
  have hc : ContinuousAt c t₀ := by
    apply continuousAt_pi.mpr
    intro i
    exact ((FiberBundle.continuousAt_totalSpace (Model n) _).mp (hu i)).2
  have hd : ContinuousAt (fun t => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (c t)) t₀ :=
    (modelBasisDet_continuous n).continuousAt.comp hc
  have ha : a ∈ (extChartAt (𝓡 n) a).source := mem_extChartAt_source a
  have hcoeff := patchedChartFrame_eval_continuousAt O a s t₀ hs ha
  have hp := hcoeff.mul hd
  apply hp.congr_of_eventuallyEq
  have hmem : ∀ᶠ t in 𝓝 t₀, s t ∈ (extChartAt (𝓡 n) a).source :=
    hs ((isOpen_extChartAt_source (I := 𝓡 n) a).mem_nhds ha)
  filter_upwards [hmem] with t ht
  have h := orientation_eval_chart_coordinates O a (s t) ht (u t)
  simpa only [Pi.mul_apply, patchedChartFrame, dif_pos ht, c, e] using h

/-- The actual B150 normal columns and the actual surface derivative columns
supply the numerator continuity at the selected seam time. -/
private theorem seam_patched_frame_numerator_continuousAt : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle) (t₀ : Completion.SeamTime d),
      let s := fun t : Completion.SeamTime d => CompletionNormalMetricSeam.seamSurface d side (z,t);
      let u := fun t => patchedChartFrame (s t₀) (s t);
      ContinuousAt (fun t => G.ambientOrientation.topForm (Completion.surfaceMap d (s t))
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) (s t) (u t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) (s t) (u t 1),
          CompletionNormalMetricSeam.seamNormalAmbient d side (z,t) (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          CompletionNormalMetricSeam.seamNormalAmbient d side (z,t) (EuclideanSpace.basisFun (Fin 2) ℝ 1)]) t₀ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z t₀
  let s := fun t : Completion.SeamTime d => CompletionNormalMetricSeam.seamSurface d side (z,t)
  have hs : Continuous s := (CompletionNormalMetricSeam.seamSurface_smooth d side).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hf : Continuous (Completion.surfaceMap d ∘ s) := G.surfaceEmbedding.contMDiff.continuous.comp hs
  apply orientation_eval_total_continuousAt G.ambientOrientation (Completion.surfaceMap d ∘ s) t₀ _ hf.continuousAt
  intro i
  fin_cases i
  · exact seam_surface_derivative_total_continuousAt d side z t₀ 0
  · exact seam_surface_derivative_total_continuousAt d side z t₀ 1
  · exact (seam_normal_total_continuous d side z (EuclideanSpace.basisFun (Fin 2) ℝ 0)).continuousAt
  · exact (seam_normal_total_continuous d side z (EuclideanSpace.basisFun (Fin 2) ℝ 1)).continuousAt

theorem seamNativeOrientationRatio_time_continuous : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle),
      Continuous (fun t : Completion.SeamTime d => seamNativeOrientationRatio d side (z,t)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have hd := seam_patched_frame_denominator d side z t₀
  exact ratio_continuousAt_of_frame d side z t₀
    (fun t => patchedChartFrame (CompletionNormalMetricSeam.seamSurface d side (z,t₀))
      (CompletionNormalMetricSeam.seamSurface d side (z,t)))
    hd.1 (seam_patched_frame_numerator_continuousAt d side z t₀) hd.2

/-- The two established actual seam properties reduce the remaining sign
question to the single original negative-time sample on each side and angle. -/
private theorem ratio_positive_of_actual_seed : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    (∀ (side : Bool) (z : Circle), 0 < seamNativeOrientationRatio d side (z, seamSampleTime d)) →
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d), 0 < seamNativeOrientationRatio d side p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro hseed side p
  exact seam_time_sign_transport d side p.1 (seamNativeOrientationRatio_time_continuous d side p.1)
    (fun t => seamNativeOrientationRatio_nonzero d side (p.1,t)) (hseed side p.1) p.2

/-- Either common strict sign of the original surface and ambient
frame evaluations gives positivity of the actual ratio. -/
private theorem seam_ratio_positive_of_common_frame_sign : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d)
      (t : Fin 2 → TangentSpace (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side p)),
      let s := CompletionNormalMetricSeam.seamSurface d side p;
      let N := CompletionNormalMetricSeam.seamNormalAmbient d side p;
      let S := G.surfaceOrientation.topForm s t;
      let A := G.ambientOrientation.topForm (Completion.surfaceMap d s)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 1),
          N (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          N (EuclideanSpace.basisFun (Fin 2) ℝ 1)];
      (0 < S ∧ 0 < A) ∨ (S < 0 ∧ A < 0) → 0 < seamNativeOrientationRatio d side p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p t h
  have hi := seam_ratio_frame_identity d side p t
  rcases h with ⟨hs, ha⟩ | ⟨hs, ha⟩
  · rw [(eq_div_iff (ne_of_gt hs)).2 hi]
    exact div_pos ha hs
  · rw [(eq_div_iff (ne_of_lt hs)).2 hi]
    exact div_pos_of_neg_of_neg ha hs

/-- Reversing one vector reverses the value of an actual alternating form. -/
private theorem alternating_negative_of_positive_flip {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (f : V [⋀^Fin n]→ₗ[ℝ] ℝ)
    (v : Fin n → V) (i : Fin n) (h : 0 < f (Function.update v i (-v i))) : f v < 0 := by
  have he : f (Function.update v i (-v i)) = - f v := by
    rw [f.map_update_neg, Function.update_eq_self]
  rw [he] at h
  linarith

/-- The actual source core orientation is negative on a frame whose first
column flip is an original positive source frame. -/
private theorem surfaceCore_negative_of_positive_flip : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
      Completion.PositiveSourceFrame d p (Function.update v 0 (-v 0)) →
      G.surfaceOrientation.topForm (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) < 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p v hv
  let D := mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
  have hp := G.surfaceOrientation_core p (Function.update v 0 (-v 0)) hv
  have he : (fun i => D (Function.update v 0 (-v 0) i)) =
      Function.update (fun i => D (v i)) 0 (-D (v 0)) := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  change 0 < G.surfaceOrientation.topForm (Completion.surfaceCore d p)
    (fun i => D (Function.update v 0 (-v 0) i)) at hp
  rw [he] at hp
  exact alternating_negative_of_positive_flip (G.surfaceOrientation.topForm (Completion.surfaceCore d p)).toAlternatingMap
    (fun i => D (v i)) 0 hp

/-- The same one-column reversal applies to the original ambient core. -/
private theorem ambientCore_negative_of_positive_flip : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (p : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) p),
      Completion.PositiveAmbientFrame d p (Function.update v 0 (-v 0)) →
      G.ambientOrientation.topForm (Completion.ambientCore d p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) < 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p v hv
  let D := mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p
  have hp := G.ambientOrientation_core p (Function.update v 0 (-v 0)) hv
  have he : (fun i => D (Function.update v 0 (-v 0) i)) =
      Function.update (fun i => D (v i)) 0 (-D (v 0)) := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  change 0 < G.ambientOrientation.topForm (Completion.ambientCore d p)
    (fun i => D (Function.update v 0 (-v 0) i)) at hp
  rw [he] at hp
  exact alternating_negative_of_positive_flip (G.ambientOrientation.topForm (Completion.ambientCore d p)).toAlternatingMap
    (fun i => D (v i)) 0 hp

/-- The sample is represented by the original compact source collar. -/
private def sampleSourceCore {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) : PuncturedSource d :=
  let τ := Completion.compactSeamTime d (seamSampleTime d) (le_of_lt (seamSampleTime_negative d))
  if side then restrictedOuterSourceCollar d (z,τ) else restrictedInnerSourceCollar d (z,τ)

private theorem sample_seamSurface_eq_core {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    CompletionNormalMetricSeam.seamSurface d side (z, seamSampleTime d) =
      Completion.surfaceCore d (sampleSourceCore d side z) := by
  cases side <;> simp [CompletionNormalMetricSeam.seamSurface, Completion.outerSurfaceSeam,
    Completion.innerSurfaceSeam, sampleSourceCore, le_of_lt (seamSampleTime_negative d)]

private theorem sample_surfaceMap_eq_core {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    Completion.surfaceMap d (CompletionNormalMetricSeam.seamSurface d side (z, seamSampleTime d)) =
      Completion.ambientCore d (globalProperTransform d (sampleSourceCore d side z)) := by
  rw [sample_seamSurface_eq_core, Completion.surfaceMap_core]

/-- The actual sample radii satisfy the original width restrictions. -/
private theorem sample_radial_radii_pos {K : Representative} (d : ImmersedDisk K) :
    0 < 1 + (seamSampleTime d : ℝ) ∧
    0 < (punctureGeometry d).radius - (seamSampleTime d : ℝ) ∧
    (punctureGeometry d).radius - (seamSampleTime d : ℝ) <
      (punctureGeometry d).radius + uniformCollarWidth d := by
  have hw := (globalCollarWidth_properties d).1
  have hwu := (globalCollarWidth_properties d).2.1
  have hu := (uniformCollarWidth_properties d).2.1
  have hr := (punctureGeometry d).radius_pos
  change 0 < 1 + (-globalCollarWidth d / 2) ∧
    0 < (punctureGeometry d).radius - (-globalCollarWidth d / 2) ∧
    (punctureGeometry d).radius - (-globalCollarWidth d / 2) <
      (punctureGeometry d).radius + uniformCollarWidth d
  constructor <;> [linarith; constructor <;> linarith]

/-- Radial determinant signs at the literal negative sample, before the
incoming positive straightening and the core chart transports. -/
private theorem sample_radial_ambient_signs {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    0 < LinearMap.det (fderiv ℝ (radialAmbient K z (1 + (seamSampleTime d : ℝ)) 1) 0).toLinearMap ∧
    LinearMap.det (fderiv ℝ (radialAmbient unknotRepresentative z
      ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1)) 0).toLinearMap < 0 := by
  exact ⟨(radial_jacobian_signs K z _ (sample_radial_radii_pos d).1).1,
    (radial_jacobian_signs unknotRepresentative z _ (sample_radial_radii_pos d).2.1).2⟩

/-- The original incoming straightening is applied inside its certified
source and preserves the negative sample radial Jacobian. -/
private theorem sample_inner_straightened_jacobian_neg {K : Representative}
    (d : ImmersedDisk K) (z : Circle) :
    LinearMap.det (fderiv ℝ ((punctureGeometry d).chart ∘ radialAmbient unknotRepresentative z
      ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1)) 0).toLinearMap < 0 := by
  let g := punctureGeometry d
  let r := g.radius - (seamSampleTime d : ℝ)
  have hr : 0 < r := (sample_radial_radii_pos d).2.1
  have hbound : r < g.radius + uniformCollarWidth d := (sample_radial_radii_pos d).2.2
  have hsource : radialAmbient unknotRepresentative z r (-1) 0 ∈ g.chart.source := by
    apply (uniformCollarWidth_properties d).2.2.2.2.1
    rw [Metric.mem_closedBall, dist_zero_right, radialAmbient_norm]
    simpa [abs_of_pos hr] using le_of_lt hbound
  rw [fderiv_comp 0 (g.smooth.differentiable (by simp) _)
    ((radialAmbient_contDiff unknotRepresentative z r (-1)).differentiable (by simp) _)]
  change LinearMap.det ((fderiv ℝ g.chart _).toLinearMap.comp
    (fderiv ℝ (radialAmbient unknotRepresentative z r (-1)) 0).toLinearMap) < 0
  rw [LinearMap.det_comp]
  exact mul_neg_of_pos_of_neg (g.positive _ hsource) (sample_radial_ambient_signs d z).2

/-- The literal ordered radial and positive angular directions on the
original source plane have determinant εa for every circle point. -/
private theorem source_radial_angular_det_all (z : Circle) (a ε : ℝ) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      ![ε • circlePoint z, a • (WithLp.toLp 2 ![-circlePoint z 1, circlePoint z 0] : Model 2)] = ε * a := by
  have hunit : (circlePoint z 0)^2 + (circlePoint z 1)^2 = 1 := by
    change (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates z 0)^2 +
      (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates z 1)^2 = 1
    rw [KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_eq_re_im]
    have h := Complex.normSq_eq_norm_sq (z : ℂ)
    simpa [Complex.normSq_apply, Circle.norm_coe, pow_two] using h
  rw [Module.Basis.det_apply]
  simp only [Basis.toMatrix_apply, Basis.coord_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis_repr_apply, Matrix.det_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, PiLp.smul_apply, WithLp.ofLp_toLp, Fin.isValue, smul_eq_mul]
  calc
    _ = ε * a * ((circlePoint z 0)^2 + (circlePoint z 1)^2) := by ring
    _ = ε * a := by rw [hunit, mul_one]

/-- The literal source radial/angular columns have outgoing positive and
incoming negative determinant at the original sample radii. -/
private theorem sample_source_direction_signs {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      ![circlePoint z, (1 + (seamSampleTime d : ℝ)) •
        (WithLp.toLp 2 ![-circlePoint z 1, circlePoint z 0] : Model 2)] ∧
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      ![-circlePoint z, ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) •
        (WithLp.toLp 2 ![-circlePoint z 1, circlePoint z 0] : Model 2)] < 0 := by
  constructor
  · have h := source_radial_angular_det_all z (1 + (seamSampleTime d : ℝ)) 1
    simp only [one_smul, one_mul] at h
    rw [h]
    exact (sample_radial_radii_pos d).1
  · have h := source_radial_angular_det_all z ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1)
    simp only [neg_one_smul, neg_one_mul] at h
    rw [h]
    exact neg_neg_of_pos (sample_radial_radii_pos d).2.1

/-- An actual open negative-time neighborhood of the original sample. -/
private def sampleStrip {K : Representative} (d : ImmersedDisk K) (n : ℕ) :
    TopologicalSpace.Opens (Model (n + 2)) :=
  ⟨{x | |x 0| < globalCollarWidth d / 4},
    isOpen_lt ((PiLp.proj 2 (fun _ : Fin (n + 2) => ℝ) 0 : Model (n + 2) →L[ℝ] ℝ).continuous.abs) continuous_const⟩

private def sampleStripZero {K : Representative} (d : ImmersedDisk K) (n : ℕ) : sampleStrip d n :=
  ⟨0, by
    change |(0 : Model (n + 2)) 0| < globalCollarWidth d / 4
    simp only [PiLp.zero_apply, abs_zero]
    linarith [(globalCollarWidth_properties d).1]⟩

/-- The unchanged original compact collar time on the open sample strip. -/
private def sampleStripTime {K : Representative} (d : ImmersedDisk K) (n : ℕ)
    (x : sampleStrip d n) : CollarTime (globalCollarWidth d) :=
  ⟨-((seamSampleTime d : ℝ) + x.val 0), by
    have hx : |x.val 0| < globalCollarWidth d / 4 := x.property
    have h := abs_lt.mp hx
    change 0 ≤ -(-globalCollarWidth d / 2 + x.val 0)
    linarith [(globalCollarWidth_properties d).1], by
    have hx : |x.val 0| < globalCollarWidth d / 4 := x.property
    have h := abs_lt.mp hx
    change -(-globalCollarWidth d / 2 + x.val 0) < globalCollarWidth d
    linarith [(globalCollarWidth_properties d).1]⟩

private theorem sampleStripTime_zero {K : Representative} (d : ImmersedDisk K) (n : ℕ) :
    sampleStripTime d n (sampleStripZero d n) =
      Completion.compactSeamTime d (seamSampleTime d) (le_of_lt (seamSampleTime_negative d)) := by
  apply Subtype.ext
  simp [sampleStripTime, sampleStripZero, Completion.compactSeamTime]

private def sampleStripAngle {K : Representative} (d : ImmersedDisk K) (n : ℕ) (z : Circle)
    (x : sampleStrip d n) : Circle := z * Circle.exp (x.val 1)

private theorem sampleStripAngle_zero {K : Representative} (d : ImmersedDisk K) (n : ℕ) (z : Circle) :
    sampleStripAngle d n z (sampleStripZero d n) = z := by
  simp [sampleStripAngle, sampleStripZero]

/-- Actual source and ambient compact-collar parametrizations on the
original negative sample strips, ordered (time, angle, normal0, normal1). -/
private def sampleSourceMap {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle)
    (x : sampleStrip d 0) : PuncturedSource d :=
  let w := (sampleStripAngle d 0 z x, sampleStripTime d 0 x)
  if side then restrictedOuterSourceCollar d w else restrictedInnerSourceCollar d w

private def sampleAmbientMap {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle)
    (x : sampleStrip d 2) : GlobalBlowup d :=
  let w := (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side)
    (sampleStripAngle d 2 z x, (radialCoordinates x.val).2.2), sampleStripTime d 2 x)
  if side then globalOuterCollar d w else globalInnerCollar d w

private theorem sampleSourceMap_zero {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    sampleSourceMap d side z (sampleStripZero d 0) = sampleSourceCore d side z := by
  cases side <;> simp [sampleSourceMap, sampleStripAngle_zero, sampleStripTime_zero,
    sampleSourceCore]

private theorem sampleAmbientMap_zero {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    sampleAmbientMap d side z (sampleStripZero d 2) = globalProperTransform d (sampleSourceCore d side z) := by
  cases side <;> simp only [sampleAmbientMap, sampleStripAngle_zero, sampleStripTime_zero,
    sampleSourceCore, Bool.false_eq_true, ↓reduceIte, ASDGeometry.endKnot]
  all_goals simp [sampleStripZero, KnotHolonomy.Family.KnotTubeMap.tubeMap_zero,
    globalProperTransform_outer_collar, globalProperTransform_inner_collar]

private theorem sampleStripTime_smooth {K : Representative} (d : ImmersedDisk K) (n : ℕ) :
    ContMDiff 𝓘(ℝ, Model (n + 2)) (𝓡∂ 1) ∞ (sampleStripTime d n) := by
  have hsub : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) ∞
      (fun x : sampleStrip d n => x.val) := contMDiff_subtype_val (U := sampleStrip d n)
  have hv : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞
      (fun x : sampleStrip d n => -((seamSampleTime d : ℝ) + x.val 0)) := by
    exact (contMDiff_const.add (((PiLp.proj 2 (fun _ : Fin (n + 2) => ℝ) 0 :
      Model (n + 2) →L[ℝ] ℝ).contDiff.contMDiff).comp hsub)).neg
  rw [ContMDiff.iff_comp_isImmersionOfComplement
    (collarTime_value_isImmersionOfComplement (globalCollarWidth d))]
  constructor
  · apply continuous_induced_rng.mpr
    exact hv.continuous
  · exact hv

private theorem sampleStripAngle_smooth {K : Representative} (d : ImmersedDisk K) (n : ℕ) (z : Circle) :
    ContMDiff 𝓘(ℝ, Model (n + 2)) (𝓡 1) ∞ (sampleStripAngle d n z) := by
  have hsub : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) ∞
      (fun x : sampleStrip d n => x.val) := contMDiff_subtype_val (U := sampleStrip d n)
  have hcoord : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞
      (fun x : sampleStrip d n => x.val 1) :=
    ((PiLp.proj 2 (fun _ : Fin (n + 2) => ℝ) 1 : Model (n + 2) →L[ℝ] ℝ).contDiff.contMDiff).comp hsub
  exact contMDiff_const.mul (contMDiff_circleExp.comp hcoord)

private theorem sampleSourceMap_smooth {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    ContMDiff 𝓘(ℝ, Model 2) (𝓡∂ 2) ∞ (sampleSourceMap d side z) := by
  have hw := (sampleStripAngle_smooth d 0 z).prodMk (sampleStripTime_smooth d 0)
  cases side with
  | false =>
      convert (restrictedInnerSourceCollar_smooth d).comp hw using 1
      funext x
      rfl
  | true =>
      convert (restrictedOuterSourceCollar_smooth d).comp hw using 1
      funext x
      rfl

private theorem sampleAmbientMap_smooth {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    ContMDiff 𝓘(ℝ, Model 4) (𝓡∂ 4) ∞ (sampleAmbientMap d side z) := by
  have hsub : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞
      (fun x : sampleStrip d 2 => x.val) := contMDiff_subtype_val (U := sampleStrip d 2)
  let L : Model 4 →L[ℝ] Model 2 :=
    (ContinuousLinearMap.snd ℝ ℝ (Model 2)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Model 2)).comp radialCoordinates.toContinuousLinearMap)
  have hn : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 2) ∞
      (fun x : sampleStrip d 2 => (radialCoordinates x.val).2.2) := by
    convert L.contDiff.contMDiff.comp hsub using 1
    funext x
    rfl
  have hq := (sampleStripAngle_smooth d 2 z).prodMk hn
  have ht := (KnotHolonomy.Family.KnotTubeMap.tubeMap_contMDiff (ASDGeometry.endKnot (K := K) side)).comp hq
  have hw := ht.prodMk (sampleStripTime_smooth d 2)
  cases side with
  | false =>
      convert (globalInnerCollar_smooth d).comp hw using 1
      funext x
      rfl
  | true =>
      convert (globalOuterCollar_smooth d).comp hw using 1
      funext x
      rfl

/-- The original source plane is the (time,angle,0,0) subspace of
the ambient sample strip. -/
private def sampleSourcePlane {K : Representative} (d : ImmersedDisk K)
    (x : sampleStrip d 0) : sampleStrip d 2 :=
  ⟨sourcePlane x.val, by
    have hx : |x.val 0| < globalCollarWidth d / 4 := x.property
    change |sourcePlane x.val 0| < globalCollarWidth d / 4
    simpa [sourcePlane_coordinates] using hx⟩

private theorem sampleSourcePlane_zero {K : Representative} (d : ImmersedDisk K) :
    sampleSourcePlane d (sampleStripZero d 0) = sampleStripZero d 2 := by
  apply Subtype.ext
  simp [sampleSourcePlane, sampleStripZero]

private theorem sampleStripTime_sourcePlane {K : Representative} (d : ImmersedDisk K)
    (x : sampleStrip d 0) : sampleStripTime d 2 (sampleSourcePlane d x) = sampleStripTime d 0 x := by
  apply Subtype.ext
  simp [sampleStripTime, sampleSourcePlane, sourcePlane_coordinates]

private theorem sampleStripAngle_sourcePlane {K : Representative} (d : ImmersedDisk K)
    (z : Circle) (x : sampleStrip d 0) :
    sampleStripAngle d 2 z (sampleSourcePlane d x) = sampleStripAngle d 0 z x := by
  simp [sampleStripAngle, sampleSourcePlane, sourcePlane_coordinates]

private theorem sample_core_collar_square {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) (x : sampleStrip d 0) :
    globalProperTransform d (sampleSourceMap d side z x) =
      sampleAmbientMap d side z (sampleSourcePlane d x) := by
  have hn : (radialCoordinates (sampleSourcePlane d x).val).2.2 = 0 := by
    simpa [sampleSourcePlane] using congrArg (fun v : ℝ × (ℝ × Model 2) => v.2.2)
      (radialCoordinates_sourcePlane x.val)
  cases side <;> simp only [sampleSourceMap, sampleAmbientMap, Bool.false_eq_true, ↓reduceIte,
    ASDGeometry.endKnot, globalProperTransform_outer_collar, globalProperTransform_inner_collar,
    sampleStripAngle_sourcePlane, sampleStripTime_sourcePlane, hn,
    KnotHolonomy.Family.KnotTubeMap.tubeMap_zero]

private def sampleNormalVector (v : Model 2) : Model 4 :=
  radialCoordinates.symm (0, (0,v))

private theorem sampleNormalVector_first (v : Model 2) : sampleNormalVector v 0 = 0 := by
  have h := radialCoordinates_first (sampleNormalVector v)
  simpa [sampleNormalVector] using h.symm

private theorem sampleNormalVector_second (v : Model 2) : sampleNormalVector v 1 = 0 := by
  have h := radialCoordinates_second (sampleNormalVector v)
  simpa [sampleNormalVector] using h.symm

private theorem sampleNormalVector_normal (v : Model 2) : (radialCoordinates (sampleNormalVector v)).2.2 = v := by
  simp [sampleNormalVector]

/-- The normal plane lies wholly inside the original sample strip. -/
private def sampleNormalPlane {K : Representative} (d : ImmersedDisk K) (v : Model 2) : sampleStrip d 2 :=
  ⟨sampleNormalVector v, by
    change |sampleNormalVector v 0| < globalCollarWidth d / 4
    rw [sampleNormalVector_first, abs_zero]
    linarith [(globalCollarWidth_properties d).1]⟩

private theorem sampleStripTime_normalPlane {K : Representative} (d : ImmersedDisk K) (v : Model 2) :
    sampleStripTime d 2 (sampleNormalPlane d v) =
      Completion.compactSeamTime d (seamSampleTime d) (le_of_lt (seamSampleTime_negative d)) := by
  apply Subtype.ext
  simp [sampleStripTime, sampleNormalPlane, sampleNormalVector_first, Completion.compactSeamTime]

private theorem sampleStripAngle_normalPlane {K : Representative} (d : ImmersedDisk K) (z : Circle) (v : Model 2) :
    sampleStripAngle d 2 z (sampleNormalPlane d v) = z := by
  simp [sampleStripAngle, sampleNormalPlane, sampleNormalVector_second]

/-- The actual seam normal map is literally the compact ambient sample map
on the whole normal plane. -/
private theorem sample_seamDiskMap_normalPlane {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) (v : Model 2) :
    Completion.ambientCore d (sampleAmbientMap d side z (sampleNormalPlane d v)) =
      CompletionNormalMetricSeam.seamDiskMap d side (z, seamSampleTime d) v := by
  have hn : (radialCoordinates (sampleNormalPlane d v).val).2.2 = v := sampleNormalVector_normal v
  cases side <;> simp only [sampleAmbientMap, Bool.false_eq_true, ↓reduceIte,
    sampleStripAngle_normalPlane, sampleStripTime_normalPlane, hn,
    CompletionNormalMetricSeam.seamDiskMap, ASDGeometry.endKnot,
    Completion.outerSeam, Completion.innerSeam, le_of_lt (seamSampleTime_negative d), ↓reduceDIte]

private theorem sampleSourcePlane_smooth {K : Representative} (d : ImmersedDisk K) :
    ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) ∞ (sampleSourcePlane d) := by
  apply (ContMDiff.subtypeVal_comp_iff (sampleStrip d 2) (sampleSourcePlane d)).mp
  change ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) ∞ (fun x : sampleStrip d 0 => sourcePlane x.val)
  exact sourcePlane.contDiff.contMDiff.comp (contMDiff_subtype_val (U := sampleStrip d 0))

private theorem sampleNormalPlane_smooth {K : Representative} (d : ImmersedDisk K) :
    ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) ∞ (sampleNormalPlane d) := by
  apply (ContMDiff.subtypeVal_comp_iff (sampleStrip d 2) (sampleNormalPlane d)).mp
  change ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) ∞ sampleNormalVector
  have h : ContDiff ℝ ∞ sampleNormalVector := by
    exact radialCoordinates.symm.contDiff.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  exact h.contMDiff

private theorem sample_complete_surface_square {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    Completion.surfaceMap d ∘ Completion.surfaceCore d ∘ sampleSourceMap d side z =
      Completion.ambientCore d ∘ sampleAmbientMap d side z ∘ sampleSourcePlane d := by
  funext x
  exact (Completion.surfaceMap_core d (sampleSourceMap d side z x)).trans
    (congrArg (Completion.ambientCore d) (sample_core_collar_square d side z x))

private theorem sampleNormalPlane_zero {K : Representative} (d : ImmersedDisk K) :
    sampleNormalPlane d 0 = sampleStripZero d 2 := by
  apply Subtype.ext
  change radialCoordinates.symm (0 : ℝ × (ℝ × Model 2)) = 0
  exact map_zero radialCoordinates.symm

private theorem sample_complete_normal_square {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    Completion.ambientCore d ∘ sampleAmbientMap d side z ∘ sampleNormalPlane d =
      CompletionNormalMetricSeam.seamDiskMap d side (z, seamSampleTime d) := by
  funext v
  exact sample_seamDiskMap_normalPlane d side z v

/-- The actual source collar map has the original radial source values on
the whole open strip. -/
private theorem sampleSourceMap_val {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) (x : sampleStrip d 0) :
    (sampleSourceMap d side z x : Model 2) =
      if side then radialSource 0 z (1 + (seamSampleTime d : ℝ)) 1 x.val
      else radialSource (punctureGeometry d).center z
        ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1) x.val := by
  cases side <;> simp [sampleSourceMap, restrictedOuterSourceCollar,
    restrictedInnerSourceCollar, globalSourceCollarInclusion, globalCollarTimeInclusion,
    collarTimeInclusion, sampleStripAngle, sampleStripTime, radialSource]
  all_goals simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

/-- The actual exterior lift of the ambient collar map. -/
private def sampleAmbientExteriorMap {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle)
    (x : sampleStrip d 2) : globalExteriorOpen d :=
  let w := (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side)
    (sampleStripAngle d 2 z x, (radialCoordinates x.val).2.2), sampleStripTime d 2 x)
  if side then globalOuterCollarExterior d w else globalInnerCollarExterior d w

private theorem sampleAmbientMap_eq_exterior {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) (x : sampleStrip d 2) :
    sampleAmbientMap d side z x = globalExteriorInclusion d (sampleAmbientExteriorMap d side z x) := by
  cases side <;> rfl

private theorem sampleAmbientExteriorMap_val {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) (x : sampleStrip d 2) :
    ((sampleAmbientExteriorMap d side z x).val : Model 4) =
      if side then radialAmbient K z (1 + (seamSampleTime d : ℝ)) 1 x.val
      else (punctureGeometry d).chart (radialAmbient unknotRepresentative z
        ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1) x.val) := by
  cases side <;> simp [sampleAmbientExteriorMap, globalOuterCollarExterior, globalInnerCollarExterior,
    globalSphereCollarInclusion, globalCollarTimeInclusion, collarTimeInclusion,
    outerShellCollar_val, innerShellCollar_val, ASDGeometry.endKnot,
    sampleStripAngle, sampleStripTime, radialAmbient, radialTube, angularTube,
    KnotHolonomy.Family.KnotTubeMap.tubeMap_coe, radialCoordinates_first, radialCoordinates_second]
  all_goals simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] <;> rfl

/-- A local inverse of the actual open-strip inclusion, used only near 0. -/
private def sampleStripInverse {K : Representative} (d : ImmersedDisk K) (n : ℕ) :
    Model (n + 2) → sampleStrip d n :=
  ((sampleStrip d n).openPartialHomeomorphSubtypeCoe ⟨sampleStripZero d n⟩).symm

private theorem sampleStripInverse_restrict {K : Representative} (d : ImmersedDisk K) (n : ℕ)
    (x : sampleStrip d n) : sampleStripInverse d n x.val = x := by
  let e := (sampleStrip d n).openPartialHomeomorphSubtypeCoe ⟨sampleStripZero d n⟩
  change e.symm (e x) = x
  apply e.left_inv
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
  trivial

private theorem sampleStripInverse_zero {K : Representative} (d : ImmersedDisk K) (n : ℕ) :
    sampleStripInverse d n 0 = sampleStripZero d n := by
  simpa [sampleStripZero] using sampleStripInverse_restrict d n (sampleStripZero d n)

private theorem sampleStripInverse_smoothAt_zero {K : Representative} (d : ImmersedDisk K) (n : ℕ) :
    ContMDiffAt 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) ∞ (sampleStripInverse d n) 0 := by
  apply (contMDiffAt_subtype_iff (I := 𝓘(ℝ, Model (n + 2)))
    (I' := 𝓘(ℝ, Model (n + 2))) (n := ∞) (U := sampleStrip d n)
    (f := sampleStripInverse d n) (x := sampleStripZero d n)).mp
  have heq : (fun x : sampleStrip d n => sampleStripInverse d n x.val) = id := by
    funext x
    exact sampleStripInverse_restrict d n x
  rw [heq]
  exact contMDiffAt_id

private def sampleSourceLocal {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    Model 2 → PuncturedSource d := sampleSourceMap d side z ∘ sampleStripInverse d 0

private def sampleAmbientLocal {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    Model 4 → GlobalBlowup d := sampleAmbientMap d side z ∘ sampleStripInverse d 2

private theorem sampleSourceLocal_smoothAt_zero {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    ContMDiffAt 𝓘(ℝ, Model 2) (𝓡∂ 2) ∞ (sampleSourceLocal d side z) 0 := by
  exact ((sampleSourceMap_smooth d side z).contMDiffAt.comp 0 (sampleStripInverse_smoothAt_zero d 0))

private theorem sampleAmbientLocal_smoothAt_zero {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    ContMDiffAt 𝓘(ℝ, Model 4) (𝓡∂ 4) ∞ (sampleAmbientLocal d side z) 0 := by
  exact ((sampleAmbientMap_smooth d side z).contMDiffAt.comp 0 (sampleStripInverse_smoothAt_zero d 2))

private theorem sampleStripInverse_val_of_mem {K : Representative} (d : ImmersedDisk K) (n : ℕ)
    (x : Model (n + 2)) (hx : x ∈ sampleStrip d n) : (sampleStripInverse d n x).val = x := by
  simpa using congrArg Subtype.val (sampleStripInverse_restrict d n ⟨x,hx⟩)

private theorem sampleStrip_mem_nhds_zero {K : Representative} (d : ImmersedDisk K) (n : ℕ) :
    (sampleStrip d n : Set (Model (n + 2))) ∈ 𝓝 0 :=
  (sampleStrip d n).isOpen.mem_nhds (sampleStripZero d n).property

/-- The original local source coordinate map agrees with the literal radial
source on a neighborhood of the actual sample. -/
private theorem sampleSourceLocal_eventually_radial {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    (fun x : Model 2 => (sampleSourceLocal d side z x : Model 2)) =ᶠ[𝓝 0]
      (if side then radialSource 0 z (1 + (seamSampleTime d : ℝ)) 1
       else radialSource (punctureGeometry d).center z
        ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1)) := by
  filter_upwards [sampleStrip_mem_nhds_zero d 0] with x hx
  have h := sampleSourceMap_val d side z (sampleStripInverse d 0 x)
  rw [sampleStripInverse_val_of_mem d 0 x hx] at h
  cases side <;> simpa [sampleSourceLocal, Function.comp_def] using h

private def sampleAmbientExteriorLocal {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    Model 4 → globalExteriorOpen d := sampleAmbientExteriorMap d side z ∘ sampleStripInverse d 2

/-- The original exterior local map agrees with the radial ambient model or
the positive puncture-chart composite on a neighborhood of the sample. -/
private theorem sampleAmbientExteriorLocal_eventually_radial {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    (fun x : Model 4 => ((sampleAmbientExteriorLocal d side z x).val : Model 4)) =ᶠ[𝓝 0]
      (if side then radialAmbient K z (1 + (seamSampleTime d : ℝ)) 1
       else (punctureGeometry d).chart ∘ radialAmbient unknotRepresentative z
        ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1)) := by
  filter_upwards [sampleStrip_mem_nhds_zero d 2] with x hx
  have h := sampleAmbientExteriorMap_val d side z (sampleStripInverse d 2 x)
  rw [sampleStripInverse_val_of_mem d 2 x hx] at h
  cases side <;> simpa [sampleAmbientExteriorLocal, Function.comp_def] using h

private theorem sampleSourceLocal_zero {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    sampleSourceLocal d side z 0 = sampleSourceCore d side z := by
  simp [sampleSourceLocal, sampleStripInverse_zero, sampleSourceMap_zero]

private theorem sampleAmbientLocal_zero {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    sampleAmbientLocal d side z 0 = globalProperTransform d (sampleSourceCore d side z) := by
  simp [sampleAmbientLocal, sampleStripInverse_zero, sampleAmbientMap_zero]

private theorem sampleAmbientLocal_eq_exterior {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) : sampleAmbientLocal d side z =
      globalExteriorInclusion d ∘ sampleAmbientExteriorLocal d side z := by
  funext x
  exact sampleAmbientMap_eq_exterior d side z _

/-- The original compact collar square holds as a germ on Euclidean source
coordinates around the actual sample. -/
private theorem sample_local_surface_square {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    (Completion.surfaceMap d ∘ Completion.surfaceCore d ∘ sampleSourceLocal d side z) =ᶠ[𝓝 0]
      (Completion.ambientCore d ∘ sampleAmbientLocal d side z ∘ sourcePlane) := by
  filter_upwards [sampleStrip_mem_nhds_zero d 0] with x hx
  let u : sampleStrip d 0 := ⟨x,hx⟩
  have hu : sampleStripInverse d 0 x = u := by
    simpa [u] using sampleStripInverse_restrict d 0 u
  have hv : sampleStripInverse d 2 (sourcePlane x) = sampleSourcePlane d u := by
    simpa [sampleSourcePlane, u] using sampleStripInverse_restrict d 2 (sampleSourcePlane d u)
  simpa [sampleSourceLocal, sampleAmbientLocal, Function.comp_def, hu, hv] using
    congrFun (sample_complete_surface_square d side z) u

/-- On the normal plane the actual Euclidean local map agrees globally with
the original B150 seam disk map. -/
private theorem sample_local_normal_square {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    Completion.ambientCore d ∘ sampleAmbientLocal d side z ∘ sampleNormalVector =
      CompletionNormalMetricSeam.seamDiskMap d side (z, seamSampleTime d) := by
  funext v
  have hv : sampleStripInverse d 2 (sampleNormalVector v) = sampleNormalPlane d v := by
    simpa [sampleNormalPlane] using sampleStripInverse_restrict d 2 (sampleNormalPlane d v)
  simpa [sampleAmbientLocal, Function.comp_def, hv] using
    sample_seamDiskMap_normalPlane d side z v

/-- The actual local source coordinate derivative is exactly the original
radial source derivative, including the original sign. -/
private theorem sampleSourceLocal_fderiv_radial {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    fderiv ℝ (fun x : Model 2 => (sampleSourceLocal d side z x : Model 2)) 0 =
      fderiv ℝ (if side then radialSource 0 z (1 + (seamSampleTime d : ℝ)) 1
        else radialSource (punctureGeometry d).center z
          ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1)) 0 :=
  (sampleSourceLocal_eventually_radial d side z).fderiv_eq

/-- The actual local exterior coordinate derivative is exactly the original
radial ambient derivative or the straightened incoming derivative. -/
private theorem sampleAmbientExteriorLocal_fderiv_radial {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    fderiv ℝ (fun x : Model 4 => ((sampleAmbientExteriorLocal d side z x).val : Model 4)) 0 =
      fderiv ℝ (if side then radialAmbient K z (1 + (seamSampleTime d : ℝ)) 1
        else (punctureGeometry d).chart ∘ radialAmbient unknotRepresentative z
          ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1)) 0 :=
  (sampleAmbientExteriorLocal_eventually_radial d side z).fderiv_eq

/-- Literal radial source derivative in the time-coordinate direction. -/
private theorem radialSource_time_line_hasDerivAt (p : Model 2) (z : Circle) (a ε : ℝ) :
    HasDerivAt (fun t : ℝ => radialSource p z a ε (t • EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (ε • circlePoint z) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul ε).const_add a).smul_const (circlePoint z)
  convert h.const_add p using 1 <;>
    simp [radialSource, EuclideanSpace.basisFun_apply, PiLp.smul_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Literal radial source derivative in the positive angular direction. -/
private theorem radialSource_angle_line_hasDerivAt (p : Model 2) (z : Circle) (a ε : ℝ) :
    HasDerivAt (fun t : ℝ => radialSource p z a ε (t • EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (a • (WithLp.toLp 2 ![-circlePoint z 1, circlePoint z 0] : Model 2)) 0 := by
  have hcircle := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve_coe_hasDerivAt z)
  have hvec : Complex.orthonormalBasisOneI.repr ((z : ℂ) * Complex.I) =
      (WithLp.toLp 2 ![-circlePoint z 1, circlePoint z 0] : Model 2) := by
    change Complex.orthonormalBasisOneI.repr ((z : ℂ) * Complex.I) =
      (WithLp.toLp 2 ![-(KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates z) 1,
        (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates z) 0] : Model 2)
    rw [KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_eq_re_im]
    rw [show Complex.orthonormalBasisOneI.repr ((z : ℂ) * Complex.I) =
      WithLp.toLp 2 ![((z : ℂ) * Complex.I).re, ((z : ℂ) * Complex.I).im] from
        congrArg (WithLp.toLp 2) (Complex.orthonormalBasisOneI_repr_apply _)]
    simp
  have hrot : HasDerivAt (fun t : ℝ => circlePoint (z * Circle.exp t))
      (WithLp.toLp 2 ![-circlePoint z 1, circlePoint z 0] : Model 2) 0 := by
    rw [← hvec]
    simpa only [Function.comp_def,
      KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve,
      KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates] using! hcircle
  have h := (hrot.const_smul a).const_add p
  convert h using 1 <;>
    simp [radialSource, EuclideanSpace.basisFun_apply, PiLp.smul_apply]

/-- The two actual Euclidean derivative columns of radialSource have the
ordered radial and positive angular values used in the source determinant. -/
private theorem radialSource_fderiv_columns (p : Model 2) (z : Circle) (a ε : ℝ) :
    (fderiv ℝ (radialSource p z a ε) 0) (EuclideanSpace.basisFun (Fin 2) ℝ 0) = ε • circlePoint z ∧
    (fderiv ℝ (radialSource p z a ε) 0) (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      a • (WithLp.toLp 2 ![-circlePoint z 1, circlePoint z 0] : Model 2) := by
  have hf := ((radialSource_contDiff p z a ε).differentiable (by simp) 0).hasFDerivAt
  have h0 := hf.comp_hasDerivAt_of_eq (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)) (by simp)
  have h1 := hf.comp_hasDerivAt_of_eq (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1)) (by simp)
  constructor
  · simpa using h0.unique (radialSource_time_line_hasDerivAt p z a ε)
  · simpa using h1.unique (radialSource_angle_line_hasDerivAt p z a ε)

private theorem radialSource_fderiv_det (p : Model 2) (z : Circle) (a ε : ℝ) :
    LinearMap.det (fderiv ℝ (radialSource p z a ε) 0).toLinearMap = ε * a := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ (radialSource p z a ε) 0).toLinearMap =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.toMatrix
        (fun i => (fderiv ℝ (radialSource p z a ε) 0) (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
  rw [hmat, ← Module.Basis.det_apply]
  have hfun : (fun i : Fin 2 => (fderiv ℝ (radialSource p z a ε) 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      ![ε • circlePoint z, a • (WithLp.toLp 2 ![-circlePoint z 1, circlePoint z 0] : Model 2)] := by
    funext i
    fin_cases i
    · exact (radialSource_fderiv_columns p z a ε).1
    · exact (radialSource_fderiv_columns p z a ε).2
  rw [hfun]
  exact source_radial_angular_det_all z a ε

/-- The actual Euclidean source collar map has the original outgoing
positive and incoming negative derivative determinants at the sample. -/
private theorem sampleSourceLocal_fderiv_signs {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    0 < LinearMap.det (fderiv ℝ (fun x : Model 2 => (sampleSourceLocal d true z x : Model 2)) 0).toLinearMap ∧
    LinearMap.det (fderiv ℝ (fun x : Model 2 => (sampleSourceLocal d false z x : Model 2)) 0).toLinearMap < 0 := by
  rw [sampleSourceLocal_fderiv_radial, sampleSourceLocal_fderiv_radial]
  simp only [Bool.false_eq_true, ↓reduceIte, ite_true, ite_false, radialSource_fderiv_det, one_mul, neg_one_mul]
  exact ⟨(sample_radial_radii_pos d).1, neg_neg_of_pos (sample_radial_radii_pos d).2.1⟩

/-- The actual exterior collar coordinate derivative has the outgoing
positive and incoming negative determinant at the original sample. -/
private theorem sampleAmbientExteriorLocal_fderiv_signs {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    0 < LinearMap.det (fderiv ℝ (fun x : Model 4 =>
      ((sampleAmbientExteriorLocal d true z x).val : Model 4)) 0).toLinearMap ∧
    LinearMap.det (fderiv ℝ (fun x : Model 4 =>
      ((sampleAmbientExteriorLocal d false z x).val : Model 4)) 0).toLinearMap < 0 := by
  rw [sampleAmbientExteriorLocal_fderiv_radial, sampleAmbientExteriorLocal_fderiv_radial]
  simp only [Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]
  exact ⟨(sample_radial_ambient_signs d z).1, sample_inner_straightened_jacobian_neg d z⟩

/-- The original compact source tangent frame is the derivative of the
actual local collar parameterization, in time/angle order. -/
private def sampleSourceCoreFrame {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    Fin 2 → TangentSpace (𝓡∂ 2) (sampleSourceLocal d side z 0) :=
  fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡∂ 2) (sampleSourceLocal d side z) 0
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i))

/-- The original source-plane coordinate columns are the actual derivative
of the literal Euclidean source collar map. -/
private theorem sampleSourceCoreFrame_coordinates {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → Model 2)
      (sampleSourceLocal d side z 0) (sampleSourceCoreFrame d side z i)) =
    (fun i => fderiv ℝ (fun x : Model 2 => (sampleSourceLocal d side z x : Model 2)) 0
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  funext i
  let b := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have h := mvfderiv_comp_apply (I := 𝓡∂ 2) (I' := 𝓘(ℝ, Model 2)) (0 : Model 2)
    ((puncturedSource_inclusion_smooth d).contMDiffAt.mdifferentiableAt (by simp))
    ((sampleSourceLocal_smoothAt_zero d side z).mdifferentiableAt (by simp)) b
  rw [mvfderiv_eq_fderiv] at h
  simpa [sampleSourceCoreFrame, b, Function.comp_def] using h.symm

private theorem sampleSourceCoreFrame_det {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → Model 2)
        (sampleSourceLocal d side z 0) (sampleSourceCoreFrame d side z i)) =
    LinearMap.det (fderiv ℝ (fun x : Model 2 => (sampleSourceLocal d side z x : Model 2)) 0).toLinearMap := by
  rw [sampleSourceCoreFrame_coordinates, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  rw [Module.Basis.det_apply]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply]

/-- The outgoing actual compact-source frame meets the original positive
source-frame predicate. -/
private theorem sampleSourceCoreFrame_outgoing_positive {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    Completion.PositiveSourceFrame d (sampleSourceLocal d true z 0) (sampleSourceCoreFrame d true z) := by
  unfold Completion.PositiveSourceFrame
  rw [sampleSourceCoreFrame_det]
  exact (sampleSourceLocal_fderiv_signs d z).1

/-- Incoming uses the original positive-source predicate on the first-column
reversal, because its actual unflipped coordinate determinant is negative. -/
private theorem sampleSourceCoreFrame_incoming_flipped_positive {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    Completion.PositiveSourceFrame d (sampleSourceLocal d false z 0)
      (Function.update (sampleSourceCoreFrame d false z) 0 (-sampleSourceCoreFrame d false z 0)) := by
  unfold Completion.PositiveSourceFrame
  let D := mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → Model 2) (sampleSourceLocal d false z 0)
  have he : (fun i => D (Function.update (sampleSourceCoreFrame d false z) 0
      (-sampleSourceCoreFrame d false z 0) i)) =
      Function.update (fun i => D (sampleSourceCoreFrame d false z i)) 0
        (-D (sampleSourceCoreFrame d false z 0)) := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => D (Function.update (sampleSourceCoreFrame d false z) 0
      (-sampleSourceCoreFrame d false z 0) i))
  rw [he, AlternatingMap.map_update_neg, Function.update_eq_self]
  change 0 < -(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → Model 2)
      (sampleSourceLocal d false z 0) (sampleSourceCoreFrame d false z i))
  rw [sampleSourceCoreFrame_det]
  exact neg_pos.mpr (sampleSourceLocal_fderiv_signs d z).2

/-- The original compact ambient frame is the derivative of the actual
local collar parameterization in time/angle/normal order. -/
private def sampleAmbientCoreFrame {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    Fin 4 → TangentSpace (𝓡∂ 4) (sampleAmbientLocal d side z 0) :=
  fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡∂ 4) (sampleAmbientLocal d side z) 0
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 4)).symm
      (EuclideanSpace.basisFun (Fin 4) ℝ i))

/-- Original global piece-chart coordinate columns of that frame are the
Euclidean derivative columns of the actual chart/local-collar composite. -/
private theorem sampleAmbientCoreFrame_chart_coordinates {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    let q := sampleAmbientExteriorLocal d side z 0;
    let c := (globalPieceChart d (.inl q)).extend (𝓡∂ 4);
    (fun i => mvfderiv (𝓡∂ 4) c (sampleAmbientLocal d side z 0) (sampleAmbientCoreFrame d side z i)) =
    (fun i => fderiv ℝ (c ∘ sampleAmbientLocal d side z) 0 (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  let q := sampleAmbientExteriorLocal d side z 0
  let e := globalPieceChart d (.inl q)
  let c := e.extend (𝓡∂ 4)
  have hbase : sampleAmbientLocal d side z 0 = globalBlowupQuotient d (.inl q) := by
    change sampleAmbientLocal d side z 0 = globalExteriorInclusion d q
    exact congrFun (sampleAmbientLocal_eq_exterior d side z) 0
  have hs : sampleAmbientLocal d side z 0 ∈ e.source := by
    rw [hbase]
    exact globalPieceChart_mem_source d (.inl q)
  have he : e ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨.inl q, rfl⟩
  funext i
  let b := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 4)).symm
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have h := mvfderiv_comp_apply (I := 𝓡∂ 4) (I' := 𝓘(ℝ, Model 4)) (0 : Model 4)
    (e.mdifferentiableAt_extend he hs)
    ((sampleAmbientLocal_smoothAt_zero d side z).mdifferentiableAt (by simp)) b
  rw [mvfderiv_eq_fderiv] at h
  simpa [sampleAmbientCoreFrame, b, c, e, Function.comp_def] using h.symm

private theorem sampleAmbientExteriorMap_smooth {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    ContMDiff 𝓘(ℝ, Model 4) (𝓡∂ 4) ∞ (sampleAmbientExteriorMap d side z) := by
  have hsub : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞
      (fun x : sampleStrip d 2 => x.val) := contMDiff_subtype_val (U := sampleStrip d 2)
  let L : Model 4 →L[ℝ] Model 2 :=
    (ContinuousLinearMap.snd ℝ ℝ (Model 2)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Model 2)).comp radialCoordinates.toContinuousLinearMap)
  have hn : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 2) ∞
      (fun x : sampleStrip d 2 => (radialCoordinates x.val).2.2) := by
    convert L.contDiff.contMDiff.comp hsub using 1
    funext x
    rfl
  have hq := (sampleStripAngle_smooth d 2 z).prodMk hn
  have ht := (KnotHolonomy.Family.KnotTubeMap.tubeMap_contMDiff (ASDGeometry.endKnot (K := K) side)).comp hq
  have hw := ht.prodMk (sampleStripTime_smooth d 2)
  cases side with
  | false =>
      convert (globalInnerCollarExterior_smooth d).comp hw using 1
      funext x
      rfl
  | true =>
      convert (globalOuterCollarExterior_smooth d).comp hw using 1
      funext x
      rfl

private theorem sampleAmbientExteriorLocal_smoothAt_zero {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    ContMDiffAt 𝓘(ℝ, Model 4) (𝓡∂ 4) ∞ (sampleAmbientExteriorLocal d side z) 0 := by
  exact ((sampleAmbientExteriorMap_smooth d side z).contMDiffAt.comp 0 (sampleStripInverse_smoothAt_zero d 2))

/-- The actual extended global exterior chart has exactly the original
old-shell ambient chart value on its source. -/
private theorem globalExterior_extended_value {K : Representative} (d : ImmersedDisk K)
    (q r : globalExteriorOpen d) (hr : r ∈ (chartAt (EuclideanHalfSpace 4) q).source) :
    ((globalPieceChart d (.inl q)).extend (𝓡∂ 4)) (globalExteriorInclusion d r) =
      (oldShellAmbientChartAt d q.val).ambient (r.val : Model 4) := by
  have hrold : r.val ∈ (chartAt (EuclideanHalfSpace 4) q.val).source := by
    simpa only [open_halfspace_chart_source, Set.mem_preimage] using hr
  change (𝓡∂ 4) (globalExteriorChart d q (globalExteriorInclusion d r)) = _
  rw [globalExteriorChart_apply, open_halfspace_chart_apply]
  exact HalfspaceAtlas.halfspaceChart_apply_val q.val (oldShellAmbientChartAt d q.val).ambient
    (oldShellAmbientChartAt d q.val).cut hrold

/-- Near 0 the original global exterior chart reads the actual local
collar through the original old-shell ambient chart. -/
private theorem sampleAmbientChart_eventually {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    let q := sampleAmbientExteriorLocal d side z 0;
    let c := (globalPieceChart d (.inl q)).extend (𝓡∂ 4);
    (c ∘ sampleAmbientLocal d side z) =ᶠ[𝓝 0]
      ((oldShellAmbientChartAt d q.val).ambient ∘
        (fun x : Model 4 => ((sampleAmbientExteriorLocal d side z x).val : Model 4))) := by
  let q := sampleAmbientExteriorLocal d side z 0
  have hq : q ∈ (chartAt (EuclideanHalfSpace 4) q).source := mem_chart_source _ _
  have he : ContinuousAt (sampleAmbientExteriorLocal d side z) 0 :=
    (sampleAmbientExteriorLocal_smoothAt_zero d side z).continuousAt
  have hn : ∀ᶠ x in 𝓝 (0 : Model 4),
      sampleAmbientExteriorLocal d side z x ∈ (chartAt (EuclideanHalfSpace 4) q).source :=
    he ((chartAt (EuclideanHalfSpace 4) q).open_source.mem_nhds hq)
  filter_upwards [hn] with x hx
  change ((globalPieceChart d (.inl q)).extend (𝓡∂ 4)) (sampleAmbientLocal d side z x) = _
  rw [congrFun (sampleAmbientLocal_eq_exterior d side z) x]
  exact globalExterior_extended_value d q _ hx

private def sampleAmbientRadial {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) : Model 4 → Model 4 :=
  if side then radialAmbient K z (1 + (seamSampleTime d : ℝ)) 1
  else (punctureGeometry d).chart ∘ radialAmbient unknotRepresentative z
    ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1)

private theorem sampleAmbientRadial_differentiableAt_zero {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) : DifferentiableAt ℝ (sampleAmbientRadial d side z) 0 := by
  cases side with
  | false =>
      change DifferentiableAt ℝ ((punctureGeometry d).chart ∘ radialAmbient unknotRepresentative z
        ((punctureGeometry d).radius - (seamSampleTime d : ℝ)) (-1)) 0
      exact ((punctureGeometry d).smooth.differentiable (by simp) _).comp 0
        ((radialAmbient_contDiff unknotRepresentative z _ (-1)).differentiable (by simp) 0)
  | true =>
      exact (radialAmbient_contDiff K z _ 1).differentiable (by simp) 0

/-- The original global orientation coefficient exactly cancels the original
old-shell chart Jacobian on the actual sample ambient frame. -/
private theorem sampleAmbient_weighted_chart_det {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    let q := sampleAmbientExteriorLocal d side z 0;
    let c := (globalPieceChart d (.inl q)).extend (𝓡∂ 4);
    globalOrientationCoefficient d (.inl q) (c (sampleAmbientLocal d side z 0)) *
      LinearMap.det (fderiv ℝ (c ∘ sampleAmbientLocal d side z) 0).toLinearMap =
      LinearMap.det (fderiv ℝ (sampleAmbientRadial d side z) 0).toLinearMap := by
  let q := sampleAmbientExteriorLocal d side z 0
  let c := (globalPieceChart d (.inl q)).extend (𝓡∂ 4)
  let a := oldShellAmbientChartAt d q.val
  let f := sampleAmbientRadial d side z
  have hE : (fun x : Model 4 => ((sampleAmbientExteriorLocal d side z x).val : Model 4)) =ᶠ[𝓝 0] f :=
    sampleAmbientExteriorLocal_eventually_radial d side z
  have hC := sampleAmbientChart_eventually d side z
  have hg : (c ∘ sampleAmbientLocal d side z) =ᶠ[𝓝 0] (a.ambient ∘ f) :=
    hC.trans (hE.mono fun x hx => congrArg a.ambient hx)
  have hzero : (q.val : Model 4) = f 0 := hE.eq_of_nhds
  have hq : (q.val : Model 4) ∈ a.ambient.source := by
    have h := mem_chart_source (EuclideanHalfSpace 4) q.val
    exact h
  have hfsource : f 0 ∈ a.ambient.source := by rw [← hzero]; exact hq
  have hchartvalue : c (sampleAmbientLocal d side z 0) = a.ambient (f 0) := by
    exact hg.eq_of_nhds
  have hd : fderiv ℝ (c ∘ sampleAmbientLocal d side z) 0 =
      fderiv ℝ (a.ambient ∘ f) 0 := hg.fderiv_eq
  have hw := ambient_weighted_coordinate_transition a f 0
    (sampleAmbientRadial_differentiableAt_zero d side z) hfsource
  change HalfspaceAtlas.orientationDensity a (c (sampleAmbientLocal d side z 0)) *
    LinearMap.det (fderiv ℝ (c ∘ sampleAmbientLocal d side z) 0).toLinearMap = _
  rw [hchartvalue, hd]
  exact hw

private theorem sampleAmbientCoreFrame_chart_det {K : Representative} (d : ImmersedDisk K) (side : Bool) (z : Circle) :
    let q := sampleAmbientExteriorLocal d side z 0;
    let c := (globalPieceChart d (.inl q)).extend (𝓡∂ 4);
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => mvfderiv (𝓡∂ 4) c (sampleAmbientLocal d side z 0) (sampleAmbientCoreFrame d side z i)) =
    LinearMap.det (fderiv ℝ (c ∘ sampleAmbientLocal d side z) 0).toLinearMap := by
  dsimp only
  rw [sampleAmbientCoreFrame_chart_coordinates,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  rw [Module.Basis.det_apply]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply]

private theorem sampleAmbientRadial_fderiv_signs {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    0 < LinearMap.det (fderiv ℝ (sampleAmbientRadial d true z) 0).toLinearMap ∧
    LinearMap.det (fderiv ℝ (sampleAmbientRadial d false z) 0).toLinearMap < 0 := by
  exact ⟨(sample_radial_ambient_signs d z).1, sample_inner_straightened_jacobian_neg d z⟩

/-- The actual outgoing compact ambient frame satisfies the original
positive ambient-frame predicate. -/
private theorem sampleAmbientCoreFrame_outgoing_positive {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    Completion.PositiveAmbientFrame d (sampleAmbientLocal d true z 0) (sampleAmbientCoreFrame d true z) := by
  let q := sampleAmbientExteriorLocal d true z 0
  let c := (globalPieceChart d (.inl q)).extend (𝓡∂ 4)
  refine ⟨.inl q, ?_, ?_⟩
  · have hbase : sampleAmbientLocal d true z 0 = globalBlowupQuotient d (.inl q) := by
      change sampleAmbientLocal d true z 0 = globalExteriorInclusion d q
      exact congrFun (sampleAmbientLocal_eq_exterior d true z) 0
    rw [hbase]
    exact globalPieceChart_mem_source d (.inl q)
  · change 0 < globalOrientationCoefficient d (.inl q) (c (sampleAmbientLocal d true z 0)) *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡∂ 4) c (sampleAmbientLocal d true z 0) (sampleAmbientCoreFrame d true z i))
    rw [sampleAmbientCoreFrame_chart_det, sampleAmbient_weighted_chart_det]
    exact (sampleAmbientRadial_fderiv_signs d z).1


/-- The incoming compact ambient frame becomes positive after reversing its
first column, as required by the original ambient orientation predicate. -/
private theorem sampleAmbientCoreFrame_incoming_flipped_positive {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    Completion.PositiveAmbientFrame d (sampleAmbientLocal d false z 0)
      (Function.update (sampleAmbientCoreFrame d false z) 0 (-sampleAmbientCoreFrame d false z 0)) := by
  let q := sampleAmbientExteriorLocal d false z 0
  let c := (globalPieceChart d (.inl q)).extend (𝓡∂ 4)
  refine ⟨.inl q, ?_, ?_⟩
  · have hbase : sampleAmbientLocal d false z 0 = globalBlowupQuotient d (.inl q) := by
      change sampleAmbientLocal d false z 0 = globalExteriorInclusion d q
      exact congrFun (sampleAmbientLocal_eq_exterior d false z) 0
    rw [hbase]
    exact globalPieceChart_mem_source d (.inl q)
  · let D := mvfderiv (𝓡∂ 4) c (sampleAmbientLocal d false z 0)
    have he : (fun i => D (Function.update (sampleAmbientCoreFrame d false z) 0
        (-sampleAmbientCoreFrame d false z 0) i)) =
        Function.update (fun i => D (sampleAmbientCoreFrame d false z i)) 0
          (-D (sampleAmbientCoreFrame d false z 0)) := by
      funext i
      by_cases h : i = 0 <;> simp [h]
    change 0 < globalOrientationCoefficient d (.inl q) (c (sampleAmbientLocal d false z 0)) *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => D (Function.update (sampleAmbientCoreFrame d false z) 0
          (-sampleAmbientCoreFrame d false z 0) i))
    rw [he, AlternatingMap.map_update_neg, Function.update_eq_self]
    rw [mul_neg]
    change 0 < -(globalOrientationCoefficient d (.inl q) (c (sampleAmbientLocal d false z 0)) *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡∂ 4) c (sampleAmbientLocal d false z 0) (sampleAmbientCoreFrame d false z i)))
    rw [sampleAmbientCoreFrame_chart_det, sampleAmbient_weighted_chart_det]
    exact neg_pos.mpr (sampleAmbientRadial_fderiv_signs d z).2


/-- The original orientation witnesses give both actual source signs on the
compact sample frames. -/
private theorem sample_surface_core_signs : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ z : Circle,
      0 < G.surfaceOrientation.topForm (Completion.surfaceCore d (sampleSourceLocal d true z 0))
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (sampleSourceLocal d true z 0)
          (sampleSourceCoreFrame d true z i)) ∧
      G.surfaceOrientation.topForm (Completion.surfaceCore d (sampleSourceLocal d false z 0))
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (sampleSourceLocal d false z 0)
          (sampleSourceCoreFrame d false z i)) < 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro z
  exact ⟨G.surfaceOrientation_core _ _ (sampleSourceCoreFrame_outgoing_positive d z),
    surfaceCore_negative_of_positive_flip d _ _ (sampleSourceCoreFrame_incoming_flipped_positive d z)⟩

/-- The original orientation witnesses give the same two signs on the
compact ambient sample frames. -/
private theorem sample_ambient_core_signs : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ z : Circle,
      0 < G.ambientOrientation.topForm (Completion.ambientCore d (sampleAmbientLocal d true z 0))
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (sampleAmbientLocal d true z 0)
          (sampleAmbientCoreFrame d true z i)) ∧
      G.ambientOrientation.topForm (Completion.ambientCore d (sampleAmbientLocal d false z 0))
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (sampleAmbientLocal d false z 0)
          (sampleAmbientCoreFrame d false z i)) < 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro z
  exact ⟨G.ambientOrientation_core _ _ (sampleAmbientCoreFrame_outgoing_positive d z),
    ambientCore_negative_of_positive_flip d _ _ (sampleAmbientCoreFrame_incoming_flipped_positive d z)⟩

/-- The two source-plane parameter directions are the first two columns of
 the original four-dimensional Euclidean basis. -/
private theorem sourcePlane_basis_column (i : Fin 2) :
    sourcePlane (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i) := by
  fin_cases i <;> rw [sourcePlane_coordinates] <;> ext j <;> fin_cases j <;>
    simp [EuclideanSpace.basisFun_apply]

/-- The normal-plane selector is the original linear coordinate inclusion. -/
private def sampleNormalVectorCLM : Model 2 →L[ℝ] Model 4 :=
  radialCoordinates.symm.toContinuousLinearMap.comp
    ((0 : Model 2 →L[ℝ] ℝ).prod
      ((0 : Model 2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Model 2))))

private theorem sampleNormalVector_eq_CLM : sampleNormalVector = sampleNormalVectorCLM := by
  funext v
  rfl

private theorem sampleNormalVector_mfderiv (v : Model 2) :
    mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) sampleNormalVector 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm v) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (sampleNormalVector 0)).symm (sampleNormalVector v) := by
  rw [sampleNormalVector_eq_CLM]
  simp [mfderiv_eq_fderiv, NormedSpace.fromTangentSpace, tangentSpaceCastModel]

/-- The normal parameter basis gives the last two columns of the same
original four-dimensional Euclidean basis. -/
private theorem sampleNormalVector_basis_column (i : Fin 2) :
    sampleNormalVector (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      EuclideanSpace.basisFun (Fin 4) ℝ (Fin.natAdd 2 i) := by
  apply radialCoordinates.injective
  rw [sampleNormalVector, ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · fin_cases i <;> simp [EuclideanSpace.basisFun_apply, Fin.natAdd] <;> decide
  · apply Prod.ext
    · fin_cases i <;> simp [EuclideanSpace.basisFun_apply, Fin.natAdd] <;> decide
    · ext j
      fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply, Fin.natAdd] <;> decide

private theorem sampleNormalVector_zero : sampleNormalVector 0 = 0 := by
  rw [sampleNormalVector_eq_CLM]
  exact map_zero sampleNormalVectorCLM

private theorem sampleNormalVector_mdifferentiable :
    MDifferentiableAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) sampleNormalVector 0 := by
  rw [sampleNormalVector_eq_CLM]
  have hs : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) ∞ sampleNormalVectorCLM :=
    sampleNormalVectorCLM.contDiff.contMDiff
  exact hs.mdifferentiableAt (by simp)

private theorem sourcePlane_mfderiv (v : Model 2) :
    mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) sourcePlane 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm v) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (sourcePlane 0)).symm (sourcePlane v) := by
  simp [mfderiv_eq_fderiv, NormedSpace.fromTangentSpace, tangentSpaceCastModel]

/-- The chain rule along the original source plane. -/
private theorem source_plane_chain {K : Representative} (d : ImmersedDisk K)
    (f : Model 4 → GlobalBlowup d)
    (hf : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) f 0) (i : Fin 2) :
    mfderiv 𝓘(ℝ, Model 2) (𝓡∂ 4) (f ∘ sourcePlane) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      mfderiv 𝓘(ℝ, Model 4) (𝓡∂ 4) f 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 4)).symm
          (sourcePlane (EuclideanSpace.basisFun (Fin 2) ℝ i))) := by
  have hp : MDifferentiableAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) sourcePlane 0 := by
    have hs : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) ∞ sourcePlane := sourcePlane.contDiff.contMDiff
    exact hs.mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) f (sourcePlane 0) := by simpa using hf
  have h := mfderiv_comp_apply (0 : Model 2) hf' hp
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  rw [sourcePlane_mfderiv, map_zero] at h
  exact h

/-- The chain rule for an arbitrary map at the original normal plane. -/
private theorem normal_plane_chain {K : Representative} (d : ImmersedDisk K)
    (f : Model 4 → GlobalBlowup d)
    (hf : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) f 0) (i : Fin 2) :
    mfderiv 𝓘(ℝ, Model 2) (𝓡∂ 4) (f ∘ sampleNormalVector) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      mfderiv 𝓘(ℝ, Model 4) (𝓡∂ 4) f 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 4)).symm
          (sampleNormalVector (EuclideanSpace.basisFun (Fin 2) ℝ i))) := by
  have hf' : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) f (sampleNormalVector 0) := by
    rw [sampleNormalVector_zero]
    exact hf
  have h := mfderiv_comp_apply (0 : Model 2) hf' sampleNormalVector_mdifferentiable
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  rw [sampleNormalVector_mfderiv, sampleNormalVector_zero] at h
  exact h

private theorem sampleAmbientLocal_mdifferentiable_zero {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) (sampleAmbientLocal d side z) 0 := by
  exact (sampleAmbientLocal_smoothAt_zero d side z).mdifferentiableAt (by simp)

/-- Differentiating the actual local collar square preserves the original
surface and ambient maps. -/
private theorem sample_local_surface_derivative : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle),
    mfderiv 𝓘(ℝ, Model 2) (𝓡 4)
      (Completion.surfaceMap d ∘ Completion.surfaceCore d ∘ sampleSourceLocal d side z) 0 =
    mfderiv 𝓘(ℝ, Model 2) (𝓡 4)
      (Completion.ambientCore d ∘ sampleAmbientLocal d side z ∘ sourcePlane) 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z
  exact (sample_local_surface_square d side z).mfderiv_eq

/-- The actual normal-plane square has the same derivative as the original
seam disk map. -/
private theorem sample_local_normal_derivative : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle),
    mfderiv 𝓘(ℝ, Model 2) (𝓡 4)
      (Completion.ambientCore d ∘ sampleAmbientLocal d side z ∘ sampleNormalVector) 0 =
    mfderiv 𝓘(ℝ, Model 2) (𝓡 4)
      (CompletionNormalMetricSeam.seamDiskMap d side (z, seamSampleTime d)) 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z
  rw [sample_local_normal_square]

/-- The ambient-core derivative commutes with the normal-plane chain at the
original compact point. -/
private theorem ambient_core_normal_chain : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (f : Model 4 → GlobalBlowup d),
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) f 0 →
      ∀ i : Fin 2,
      mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (Completion.ambientCore d ∘ f ∘ sampleNormalVector) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (f 0)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡∂ 4) f 0
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 4)).symm
            (sampleNormalVector (EuclideanSpace.basisFun (Fin 2) ℝ i)))) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro f hf i
  have hf' : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) f (sampleNormalVector 0) := by
    rw [sampleNormalVector_zero]
    exact hf
  have hfn := hf'.comp (0 : Model 2) sampleNormalVector_mdifferentiable
  have hc : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) ((f ∘ sampleNormalVector) 0) := by
    simpa [Function.comp_def, sampleNormalVector_zero] using
      (G.ambientCore_smooth (f 0)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (0 : Model 2) hc hfn
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  rw [normal_plane_chain d f hf i] at h
  dsimp only [Function.comp_apply] at h
  rw [sampleNormalVector_zero] at h
  exact h

private theorem sourcePlane_zero : sourcePlane (0 : Model 2) = 0 := map_zero sourcePlane

private theorem sourcePlane_mdifferentiable :
    MDifferentiableAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) sourcePlane 0 := by
  have hs : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) ∞ sourcePlane := sourcePlane.contDiff.contMDiff
  exact hs.mdifferentiableAt (by simp)

/-- The ambient-core derivative commutes with the source-plane chain at the
original compact point. -/
private theorem ambient_core_source_chain : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (f : Model 4 → GlobalBlowup d),
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) f 0 →
      ∀ i : Fin 2,
      mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (Completion.ambientCore d ∘ f ∘ sourcePlane) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (f 0)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡∂ 4) f 0
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 4)).symm
            (sourcePlane (EuclideanSpace.basisFun (Fin 2) ℝ i)))) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro f hf i
  have hf' : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) f (sourcePlane 0) := by
    rw [sourcePlane_zero]
    exact hf
  have hfn := hf'.comp (0 : Model 2) sourcePlane_mdifferentiable
  have hc : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) ((f ∘ sourcePlane) 0) := by
    simpa [Function.comp_def, sourcePlane_zero] using
      (G.ambientCore_smooth (f 0)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (0 : Model 2) hc hfn
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  rw [source_plane_chain d f hf i] at h
  dsimp only [Function.comp_apply] at h
  rw [sourcePlane_zero] at h
  exact h

/-- The original completed surface map differentiates through its core. -/
private theorem surface_core_chain : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (f : Model 2 → PuncturedSource d),
      MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡∂ 2) f 0 →
      ∀ i : Fin 2,
      mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (Completion.surfaceMap d ∘ Completion.surfaceCore d ∘ f) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) (Completion.surfaceCore d (f 0))
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (f 0)
          (mfderiv 𝓘(ℝ, Model 2) (𝓡∂ 2) f 0
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
              (EuclideanSpace.basisFun (Fin 2) ℝ i)))) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro f hf i
  have hc := (G.surfaceCore_smooth (f 0)).mdifferentiableAt (by simp)
  have hs := (G.surfaceEmbedding.contMDiff (Completion.surfaceCore d (f 0))).mdifferentiableAt (by simp)
  have hcf := hc.comp (0 : Model 2) hf
  have h1 := mfderiv_comp_apply (0 : Model 2) hs hcf
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  have h2 := mfderiv_comp_apply (0 : Model 2) hc hf
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  rw [h2] at h1
  exact h1

/-- A genuine local collar square identifies the first two derivative
columns, without choosing any extra tangent or normal frame. -/
private theorem source_ambient_columns_of_germ : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (f : Model 2 → PuncturedSource d) (g : Model 4 → GlobalBlowup d),
      MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡∂ 2) f 0 →
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) g 0 →
      (Completion.surfaceMap d ∘ Completion.surfaceCore d ∘ f) =ᶠ[𝓝 0]
        (Completion.ambientCore d ∘ g ∘ sourcePlane) →
      ∀ i : Fin 2,
      mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) (Completion.surfaceCore d (f 0))
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (f 0)
          (mfderiv 𝓘(ℝ, Model 2) (𝓡∂ 2) f 0
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
              (EuclideanSpace.basisFun (Fin 2) ℝ i)))) =
      mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (g 0)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡∂ 4) g 0
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 4)).symm
            (sourcePlane (EuclideanSpace.basisFun (Fin 2) ℝ i)))) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro f g hf hg h i
  have he := h.mfderiv_eq (I := 𝓘(ℝ, Model 2)) (I' := 𝓡 4)
  have he' := congrArg (fun F => F ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
    (EuclideanSpace.basisFun (Fin 2) ℝ i))) he
  rw [surface_core_chain d f hf i] at he'
  simp only [ContinuousLinearMap.comp_apply, tangentSpaceCast] at he'
  rw [ambient_core_source_chain d g hg i] at he'
  exact he'

/-- A genuine normal-plane square identifies the original seam disk
normal derivatives with the last compact ambient columns. -/
private theorem normal_ambient_columns_of_square : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle) (g : Model 4 → GlobalBlowup d),
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡∂ 4) g 0 →
      (Completion.ambientCore d ∘ g ∘ sampleNormalVector) =
        CompletionNormalMetricSeam.seamDiskMap d side (z, seamSampleTime d) →
      ∀ i : Fin 2,
      mfderiv 𝓘(ℝ, Model 2) (𝓡 4)
        (CompletionNormalMetricSeam.seamDiskMap d side (z, seamSampleTime d)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (g 0)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡∂ 4) g 0
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 4)).symm
            (sampleNormalVector (EuclideanSpace.basisFun (Fin 2) ℝ i)))) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z g hg h i
  rw [← h, ambient_core_normal_chain d g hg i]

private theorem sampleSourceLocal_mdifferentiable_zero {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (z : Circle) :
    MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡∂ 2) (sampleSourceLocal d side z) 0 := by
  exact (sampleSourceLocal_smoothAt_zero d side z).mdifferentiableAt (by simp)

/-- The first two sample columns are the derivatives of the original local
surface square. -/
private theorem sample_source_ambient_columns : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle) (i : Fin 2),
      mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) (Completion.surfaceCore d (sampleSourceLocal d side z 0))
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (sampleSourceLocal d side z 0)
          (sampleSourceCoreFrame d side z i)) =
      mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (sampleAmbientLocal d side z 0)
        (sampleAmbientCoreFrame d side z (Fin.castAdd 2 i)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z i
  have h := source_ambient_columns_of_germ d (sampleSourceLocal d side z) (sampleAmbientLocal d side z)
    (sampleSourceLocal_mdifferentiable_zero d side z) (sampleAmbientLocal_mdifferentiable_zero d side z)
    (sample_local_surface_square d side z) i
  rw [sourcePlane_basis_column] at h
  exact h

/-- The last two sample columns are the derivatives of the original seam
disk map. -/
private theorem sample_normal_ambient_columns : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle) (i : Fin 2),
      mfderiv 𝓘(ℝ, Model 2) (𝓡 4)
        (CompletionNormalMetricSeam.seamDiskMap d side (z, seamSampleTime d)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (sampleAmbientLocal d side z 0)
        (sampleAmbientCoreFrame d side z (Fin.natAdd 2 i)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z i
  have h := normal_ambient_columns_of_square d side z (sampleAmbientLocal d side z)
    (sampleAmbientLocal_mdifferentiable_zero d side z) (sample_local_normal_square d side z) i
  rw [sampleNormalVector_basis_column] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The literal B150 normal map is the ambient derivative on the actual
sample normal columns, with its original base-point cast. -/
private theorem sample_seamNormalAmbient_column : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle) (i : Fin 2),
      CompletionNormalMetricSeam.seamNormalAmbient d side (z, seamSampleTime d)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (sampleAmbientLocal d side z 0)
        (sampleAmbientCoreFrame d side z (Fin.natAdd 2 i)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z i
  have hc : ∀ (x y : Completion.Ambient d) (e : x = y)
      (F : Model 2 →L[ℝ] TangentSpace (𝓡 4) x) (v : Model 2),
      Eq.mp (congrArg (fun q : Completion.Ambient d => Model 2 →L[ℝ] TangentSpace (𝓡 4) q) e) F v = F v := by
    intro x y e F v
    cases e
    rfl
  unfold CompletionNormalMetricSeam.seamNormalAmbient
  rw [hc _ _ (CompletionNormalMetricSeam.seamDiskMap_zero d side _) _ _]
  exact sample_normal_ambient_columns d side z i

set_option backward.isDefEq.respectTransparency false in
/-- The actual ordered seam frame agrees with the compact ambient sample
frame after applying the original completion core. -/
private theorem sample_ordered_frame_identity : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle),
    let s := CompletionNormalMetricSeam.seamSurface d side (z, seamSampleTime d);
    let t := fun i : Fin 2 => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d)
      (sampleSourceLocal d side z 0) (sampleSourceCoreFrame d side z i);
    G.ambientOrientation.topForm (Completion.surfaceMap d s)
      ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 0),
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s (t 1),
        CompletionNormalMetricSeam.seamNormalAmbient d side (z, seamSampleTime d)
          (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        CompletionNormalMetricSeam.seamNormalAmbient d side (z, seamSampleTime d)
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)] =
    G.ambientOrientation.topForm (Completion.ambientCore d (sampleAmbientLocal d side z 0))
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (sampleAmbientLocal d side z 0)
        (sampleAmbientCoreFrame d side z i)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z
  have hpoint : globalProperTransform d (sampleSourceLocal d side z 0) = sampleAmbientLocal d side z 0 := by
    rw [sampleSourceLocal_zero, sampleAmbientLocal_zero]
  rw [sample_seamSurface_eq_core, ← sampleSourceLocal_zero, Completion.surfaceMap_core, hpoint]
  congr 1
  funext i
  fin_cases i
  · have h := sample_source_ambient_columns d side z 0
    rw [Completion.surfaceMap_core, hpoint] at h
    simpa using h
  · have h := sample_source_ambient_columns d side z 1
    rw [Completion.surfaceMap_core, hpoint] at h
    simpa using h
  · have h := sample_seamNormalAmbient_column d side z 0
    rw [sample_surfaceMap_eq_core, ← sampleAmbientLocal_zero] at h
    simpa using h
  · have h := sample_seamNormalAmbient_column d side z 1
    rw [sample_surfaceMap_eq_core, ← sampleAmbientLocal_zero] at h
    simpa using h

/-- Both original core orientations have the same strict sign at the
literal negative sample. -/
private theorem sample_ratio_positive : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle), 0 < seamNativeOrientationRatio d side (z, seamSampleTime d) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z
  let t : Fin 2 → TangentSpace (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side (z, seamSampleTime d)) :=
    fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d)
      (sampleSourceLocal d side z 0) (sampleSourceCoreFrame d side z i)
  apply seam_ratio_positive_of_common_frame_sign d side (z, seamSampleTime d) t
  have hs := sample_surface_core_signs d z
  have ha := sample_ambient_core_signs d z
  cases side with
  | false =>
      right
      constructor
      · rw [sample_seamSurface_eq_core, ← sampleSourceLocal_zero]
        exact hs.2
      · rw [sample_ordered_frame_identity]
        exact ha.2
  | true =>
      left
      constructor
      · rw [sample_seamSurface_eq_core, ← sampleSourceLocal_zero]
        exact hs.1
      · rw [sample_ordered_frame_identity]
        exact ha.1

/-- The final three implications once the actual negative sample has been
shown positive; this helper does not assert the sample. -/
private theorem final_signs_of_sample : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    (∀ (side : Bool) (z : Circle), 0 < seamNativeOrientationRatio d side (z, seamSampleTime d)) →
    (∀ (side : Bool) (p : Circle × Completion.SeamTime d), 0 < seamNativeOrientationRatio d side p) ∧
    (∀ (side : Bool) (z : Circle) (t : Completion.SeamTime d),
      (t : ℝ) < 0 → 0 < seamNativeOrientationRatio d side (z,t)) ∧
    (∀ (side : Bool) (p : Circle × Completion.PositiveTime)
      (t : Fin 2 → TangentSpace (𝓡 2) (CompletionNativeEndNormalMetric.endSurface d side p)),
      0 < G.surfaceOrientation.topForm (CompletionNativeEndNormalMetric.endSurface d side p) t →
      0 < G.ambientOrientation.topForm
        (Completion.surfaceMap d (CompletionNativeEndNormalMetric.endSurface d side p))
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
            (CompletionNativeEndNormalMetric.endSurface d side p) (t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
            (CompletionNativeEndNormalMetric.endSurface d side p) (t 1),
          CompletionNativeEndNormalMetric.endNormalAmbient d side p (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          CompletionNativeEndNormalMetric.endNormalAmbient d side p (EuclideanSpace.basisFun (Fin 2) ℝ 1)]) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro hs
  have hp := ratio_positive_of_actual_seed d hs
  refine ⟨hp, ?_, ?_⟩
  · intro side z t _
    exact hp side (z,t)
  · intro side p t ht
    exact nativeEnd_frame_positive_of_ratio d side p (hp side (p.1, CompletionNormalMetricSeam.positiveToSeam d p.2)) t ht


theorem seamNativeOrientationRatio_positive : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d), 0 < seamNativeOrientationRatio d side p := by
  intro K d
  exact ratio_positive_of_actual_seed d (sample_ratio_positive d)

theorem seamNativeOrientationRatio_negative_positive : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (z : Circle) (t : Completion.SeamTime d),
      (t : ℝ) < 0 → 0 < seamNativeOrientationRatio d side (z,t) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side z t _
  exact seamNativeOrientationRatio_positive d side (z,t)

theorem nativeEnd_frame_positive : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime)
      (t : Fin 2 → TangentSpace (𝓡 2) (CompletionNativeEndNormalMetric.endSurface d side p)),
      0 < G.surfaceOrientation.topForm (CompletionNativeEndNormalMetric.endSurface d side p) t →
      0 < G.ambientOrientation.topForm
        (Completion.surfaceMap d (CompletionNativeEndNormalMetric.endSurface d side p))
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
            (CompletionNativeEndNormalMetric.endSurface d side p) (t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d)
            (CompletionNativeEndNormalMetric.endSurface d side p) (t 1),
          CompletionNativeEndNormalMetric.endNormalAmbient d side p (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          CompletionNativeEndNormalMetric.endNormalAmbient d side p (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p t ht
  exact nativeEnd_frame_positive_of_ratio d side p
    (seamNativeOrientationRatio_positive d side (p.1, CompletionNormalMetricSeam.positiveToSeam d p.2)) t ht

end KnotHolonomy.ProofExecution20261113.CompletionNativeNormalOrientation
