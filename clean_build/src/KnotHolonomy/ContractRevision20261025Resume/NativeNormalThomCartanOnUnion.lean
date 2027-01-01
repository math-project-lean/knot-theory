import KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomGlobalRaw
import KnotHolonomy.ContractRevision20261025.NativeNormalSurfaceCoreIntegrability

/-!
Local native scalar Cartan calculus for the actual inverse normal coordinates.
The open-neighborhood commutator keeps the genuine manifold Lie bracket, and
the bilinear chain rule retains both variable-field derivative terms before
they cancel. No desired Cartan equality is assumed as geometric data.

This draft is not yet qualified. Global boundary extension, global Cartan and
relative Euler/framing remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion

open KnotHolonomy.ContractRevision20261024.NativeScalarLieCommutator
open KnotHolonomy.ContractRevision20261025.NativeNormalSurfaceCoreIntegrability

section LocalNativeCalculus

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F G R : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The actual manifold derivative of a fixed continuous bilinear operation.
This is the ordinary chain rule on the genuine product-valued function. -/
theorem local_mvfderiv_bilinear (B : F →L[ℝ] G →L[ℝ] R)
    (f : M → F) (g : M → G) (p : M)
    (hf : MDifferentiableAt I 𝓘(ℝ,F) f p)
    (hg : MDifferentiableAt I 𝓘(ℝ,G) g p) (v : TangentSpace I p) :
    mvfderiv I (fun q => B (f q) (g q)) p v =
      B (f p) (mvfderiv I g p v) + B (mvfderiv I f p v) (g p) := by
  have hk := B.isBoundedBilinearMap.hasFDerivAt (f p,g p)
  have hc := mvfderiv_comp p hk.differentiableAt.mdifferentiableAt
    (hf.prodMk_space hg)
  rw [mvfderiv_eq_fderiv,hk.fderiv] at hc
  have hd := congrArg (fun L => L v) hc
  simp only [ContinuousLinearMap.comp_apply] at hd
  have hprod : mfderiv I 𝓘(ℝ,F × G) (fun q => (f q,g q)) p =
      (mfderiv I 𝓘(ℝ,F) f p).prod (mfderiv I 𝓘(ℝ,G) g p) := by
    convert! mfderiv_prodMk hf hg <;>
      simp only [modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  rw [hprod] at hd
  exact hd

variable [I.Boundaryless] [CompleteSpace E]

/-- The admitted scalar commutator localized to an actual open neighborhood.
Only f's genuine local smoothness is needed; no global extension of f is used. -/
theorem local_mvfderiv_apply_mlieBracket (f : M → F) (U : Set M) (hU : IsOpen U)
    (hf : ∀ p ∈ U, ContMDiffAt I 𝓘(ℝ,F) ∞ f p)
    (X Y : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (p : M) (hp : p ∈ U) :
    mvfderiv I f p (VectorField.mlieBracket I X Y p) =
      mvfderiv I (fun q => mvfderiv I f q (Y q)) p (X p) -
        mvfderiv I (fun q => mvfderiv I f q (X q)) p (Y p) := by
  let ψ := (extChartAt I p).symm
  let x := extChartAt I p p
  let g : E → F := fun y => f (ψ y)
  have hx : x ∈ (extChartAt I p).target := mem_extChartAt_target p
  have hxinv : (extChartAt I p).symm x = p := extChartAt_to_inv (I := I) p
  have hxU : ψ x ∈ U := by
    change (extChartAt I p).symm x ∈ U
    simpa only [hxinv] using hp
  have hψ := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p x hx).contMDiffAt
    ((isOpen_extChartAt_target (I := I) p).mem_nhds hx)
  have hg : ContDiffAt ℝ ∞ g x := ((hf (ψ x) hxU).comp x hψ).contDiffAt
  have hcomm := VectorField.fderiv_apply_lieBracket hg (by simp)
    ((chartVectorField_contDiffAt_one I p Y hY).differentiableAt (by norm_num))
    ((chartVectorField_contDiffAt_one I p X hX).differentiableAt (by norm_num))
  have he (Z : ∀ q : M, TangentSpace I q) :
      (fun y => fderiv ℝ g y (chartVectorField I p Z y)) =ᶠ[𝓝 x]
        (fun y => mvfderiv I f (ψ y) (Z (ψ y))) := by
    filter_upwards [(isOpen_extChartAt_target (I := I) p).mem_nhds hx,
      hψ.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy hyU
    exact chart_derivative_along I p Z hy ((hf (ψ y) hyU).mdifferentiableAt (by simp))
  rw [(he Y).fderiv_eq,(he X).fderiv_eq,
    chartVectorField_lieBracket_center I p X Y] at hcomm
  have hl := chart_derivative_along I (f := f) p (VectorField.mlieBracket I X Y) hx
    ((hf (ψ x) hxU).mdifferentiableAt (by simp))
  have hDY := localDerivative_evaluation_smoothAt I f Y p (hf p hp) (hY p)
  have hDX := localDerivative_evaluation_smoothAt I f X p (hf p hp) (hX p)
  have h1 := chart_derivative_along I (f := fun q => mvfderiv I f q (Y q)) p X hx
    (by simpa only [hxinv] using hDY.mdifferentiableAt (by simp))
  have h2 := chart_derivative_along I (f := fun q => mvfderiv I f q (X q)) p Y hx
    (by simpa only [hxinv] using hDX.mdifferentiableAt (by simp))
  rw [hxinv] at hl h1 h2
  rw [chartVectorField_center I p (VectorField.mlieBracket I X Y)] at hl
  rw [← hl,← h1,← h2]
  exact hcomm

/-- A literal scalar covector pulled back by the genuine derivative of f. -/
def scalarPullback (a : F → F →L[ℝ] ℝ) (f : M → F) (p : M) :
    TangentSpace I p →L[ℝ] ℝ :=
  (a (f p)).comp (mvfderiv I f p)

/-- Differentiating a pulled-back scalar covector retains the derivative of
the vector field, which is necessary for the actual Cartan formula. -/
theorem scalarPullback_derivative_along
    (a : F → F →L[ℝ] ℝ) (f : M → F) (p : M)
    (ha : ContDiffAt ℝ ∞ a (f p)) (hf : ContMDiffAt I 𝓘(ℝ,F) ∞ f p)
    (Y : ∀ q : M, TangentSpace I q)
    (hY : ContMDiffAt I I.tangent ∞ (T% Y) p) (v : TangentSpace I p) :
    mvfderiv I (fun q => scalarPullback I a f q (Y q)) p v =
      a (f p) (mvfderiv I (fun q => mvfderiv I f q (Y q)) p v) +
        fderiv ℝ a (f p) (mvfderiv I f p v) (mvfderiv I f p (Y p)) := by
  have hA := ha.contMDiffAt.comp p hf
  have hD := localDerivative_evaluation_smoothAt I f Y p hf hY
  have hb := local_mvfderiv_bilinear I (ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ))
    (fun q => a (f q)) (fun q => mvfderiv I f q (Y q)) p
    (hA.mdifferentiableAt (by simp)) (hD.mdifferentiableAt (by simp)) v
  have hc := mvfderiv_comp p (ha.differentiableAt (by simp)).mdifferentiableAt
    (hf.mdifferentiableAt (by simp))
  rw [mvfderiv_eq_fderiv] at hc
  change mvfderiv I (fun q => a (f q)) p = _ at hc
  rw [hc] at hb
  simpa only [scalarPullback,mvfderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using hb

/-- The actual manifold Cartan expression of a scalar pullback equals the
ordinary alternating derivative of its coefficient covector. The genuine Lie
bracket cancels the two genuine variable-field derivative terms. -/
theorem scalarPullback_cartan
    (a : F → F →L[ℝ] ℝ) (f : M → F) (U : Set M) (hU : IsOpen U)
    (hf : ∀ p ∈ U, ContMDiffAt I 𝓘(ℝ,F) ∞ f p)
    (X Y : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (p : M) (hp : p ∈ U)
    (ha : ContDiffAt ℝ ∞ a (f p)) :
    mvfderiv I (fun q => scalarPullback I a f q (Y q)) p (X p) -
      mvfderiv I (fun q => scalarPullback I a f q (X q)) p (Y p) -
      scalarPullback I a f p (VectorField.mlieBracket I X Y p) =
        fderiv ℝ a (f p) (mvfderiv I f p (X p)) (mvfderiv I f p (Y p)) -
          fderiv ℝ a (f p) (mvfderiv I f p (Y p)) (mvfderiv I f p (X p)) := by
  rw [scalarPullback_derivative_along I a f p ha (hf p hp) Y (hY p),
    scalarPullback_derivative_along I a f p ha (hf p hp) X (hX p)]
  simp only [scalarPullback,ContinuousLinearMap.comp_apply]
  rw [local_mvfderiv_apply_mlieBracket I f U hU hf X Y hX hY p hp,map_sub]
  ring

/-- The derivative of a genuine open-subtype inclusion is invertible. A local
inverse is constructed on the same open neighborhood; no global inverse or
surjectivity of the inclusion is assumed. -/
theorem openSubtypeInclusion_mfderiv_isInvertible
    (U : TopologicalSpace.Opens M) (p : U) :
    (mfderiv I I (Subtype.val : U → M) p).IsInvertible := by
  classical
  let g : M → U := fun q => if hq : q ∈ U then ⟨q,hq⟩ else p
  have hgp : g (p : M) = p := by simp [g,p.property]
  have hleft : g ∘ (Subtype.val : U → M) = id := by
    funext q
    simp [g,q.property]
  have hright : ((Subtype.val : U → M) ∘ g) =ᶠ[𝓝 (p : M)] id := by
    filter_upwards [U.isOpen.mem_nhds p.property] with q hq
    change (↑(if h : q ∈ U then (⟨q,h⟩ : U) else p) : M) = q
    split_ifs with h
    · rfl
    · exact (h hq).elim
  have hi : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hg : ContMDiffAt I I ∞ g (p : M) := by
    apply (ContMDiffAt.subtypeVal_comp_iff U g (p : M)).mp
    exact contMDiffAt_id.congr_of_eventuallyEq hright
  have hl := mfderiv_comp p (hg.mdifferentiableAt (by simp))
    ((hi p).mdifferentiableAt (by simp))
  rw [hleft,mfderiv_id] at hl
  have hr := mfderiv_comp (p : M) ((hi (g (p : M))).mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))
  rw [hgp,hright.mfderiv_eq (I := I) (I' := I),mfderiv_id] at hr
  let D := mfderiv I I (Subtype.val : U → M) p
  let Dinv : TangentSpace I (p : M) →L[ℝ] TangentSpace I p :=
    mfderiv I I g (p : M)
  let e : TangentSpace I p ≃L[ℝ] TangentSpace I (p : M) :=
    { toLinearEquiv :=
        { toFun := D
          invFun := Dinv
          left_inv := fun v => (congrArg (fun L => L v) hl).symm
          right_inv := fun v => (congrArg (fun L => L v) hr).symm
          map_add' := D.map_add
          map_smul' := D.map_smul }
      continuous_toFun := D.continuous
      continuous_invFun := Dinv.continuous }
  exact ⟨e,by ext v; rfl⟩

end LocalNativeCalculus

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeNormalThomLocal
open NativeNormalThomGlobalRaw NativeNormalThomOverlap

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The actual chart target pulled back along the actual open inclusion. -/
def chartComplementRegion (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) :
    Set (ASDGeometry.Complement S.completion) :=
  {q | q.val ∈ (S.metricData.normalCharts s).chart.target}

theorem chartComplementRegion_isOpen (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) : IsOpen (chartComplementRegion S s) :=
  (S.metricData.normalCharts s).chart.open_target.preimage continuous_subtype_val

def normalInverseCoordinates (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion) : Model 4 :=
  (S.metricData.normalCharts s).chart.symm q.val

theorem normalInverseCoordinates_smoothAt (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ chartComplementRegion S s) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (normalInverseCoordinates S s) q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ((S.metricData.normalCharts s).smooth_inverse.contMDiffAt
    ((S.metricData.normalCharts s).chart.open_target.mem_nhds hq)).comp q
      (contMDiff_subtype_val (I := 𝓡 4) (U := S.completion.complementOpen) (n := ∞) q)

theorem normalInverseCoordinates_off_axis (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ chartComplementRegion S s) :
    ¬ (normalInverseCoordinates S s q 2 = 0 ∧ normalInverseCoordinates S s q 3 = 0) := by
  intro hn
  have hsurf := ((S.metricData.normalCharts s).surface_iff _
    ((S.metricData.normalCharts s).chart.map_target hq)).mpr hn
  change (S.metricData.normalCharts s).chart
    ((S.metricData.normalCharts s).chart.symm q.val) ∈ range (Completion.surfaceMap d) at hsurf
  rw [(S.metricData.normalCharts s).chart.right_inv hq] at hsurf
  exact q.property hsurf

/-- The derivative of the SAME inverse normal coordinates is the composition
of the actual inverse-chart derivative and the actual complement inclusion. -/
theorem normalInverseCoordinates_derivative (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ chartComplementRegion S s) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ v : TangentSpace (𝓡 4) q,
      mvfderiv (𝓡 4) (normalInverseCoordinates S s) q v =
        mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (S.metricData.normalCharts s).chart.symm q.val
          (mfderiv (𝓡 4) (𝓡 4)
            (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) q v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro v
  have hc := (S.metricData.normalCharts s).smooth_inverse.contMDiffAt
    ((S.metricData.normalCharts s).chart.open_target.mem_nhds hq)
  have hi := contMDiff_subtype_val (I := 𝓡 4) (U := S.completion.complementOpen) (n := ∞) q
  exact mfderiv_comp_apply q (hc.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp)) v

/-- Forward and inverse derivatives cancel on the actual chart target. -/
theorem normalChart_forward_inverse_derivative (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (q : Completion.Ambient d) (hq : q ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) q,
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart (C.chart.symm q)
        (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) C.chart.symm q v) = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  have hc := C.smooth.contMDiffAt (C.chart.open_source.mem_nhds (C.chart.map_target hq))
  have hi := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hq)
  have he : (C.chart ∘ C.chart.symm) =ᶠ[𝓝 q] id := by
    filter_upwards [C.chart.open_target.mem_nhds hq] with p hp
    exact C.chart.right_inv hp
  have hd := mfderiv_comp_apply q (hc.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp)) v
  rw [he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4),mfderiv_id] at hd
  exact hd.symm

/-- The actual original angular form, on every genuine complement tangent
vector in the chart, is the scalar pullback by these SAME inverse coordinates. -/
theorem original_angular_eq_inverse_pullback (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ chartComplementRegion S s)
    (v : TangentSpace (𝓡 4) q) :
    S.angularForm q v = scalarPullback (𝓡 4) (localAngular S s)
      (normalInverseCoordinates S s) q v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := S.metricData.normalCharts s
  let z := normalInverseCoordinates S s q
  have hz : z ∈ C.chart.source := C.chart.map_target hq
  have hn : ¬ (z 2 = 0 ∧ z 3 = 0) := normalInverseCoordinates_off_axis S s q hq
  have hp : normalChartPoint S.completion C z hz hn = q := by
    apply Subtype.ext
    exact C.chart.right_inv hq
  have hv : normalChartVector S.completion C z hz hn
      (mvfderiv (𝓡 4) (normalInverseCoordinates S s) q v) = v := by
    change inclusionDerivativeInverse S.completion (normalChartPoint S.completion C z hz hn)
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z
        (mvfderiv (𝓡 4) (normalInverseCoordinates S s) q v)) = v
    rw [hp,normalInverseCoordinates_derivative S s q hq v]
    have hc := normalChart_forward_inverse_derivative S.completion
      (S.metricData.normalCharts s) q.val hq
      (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) q v)
    have he := congrArg (inclusionDerivativeInverse S.completion q) hc
    exact he.trans ((openSubtypeInclusion_mfderiv_isInvertible (𝓡 4)
      S.completion.complementOpen q).inverse_apply_eq.mpr rfl)
  calc
    S.angularForm q v = S.angularForm (normalChartPoint S.completion C z hz hn)
        (normalChartVector S.completion C z hz hn
          (mvfderiv (𝓡 4) (normalInverseCoordinates S s) q v)) := by
      rw [hp]
      exact congrArg (S.angularForm q) hv.symm
    _ = localAngular S s z (mvfderiv (𝓡 4) (normalInverseCoordinates S s) q v) := by
      simpa only [localAngular_apply] using hS.angular.2.2.2.2.2 s z hz hn
        (mvfderiv (𝓡 4) (normalInverseCoordinates S s) q v)
    _ = scalarPullback (𝓡 4) (localAngular S s) (normalInverseCoordinates S s) q v := rfl

/-- The chart tensor satisfies the literal original Cartan formula at an
actual complement point of that chart, for arbitrary original smooth fields. -/
theorem chartThom_original_cartan (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ chartComplementRegion S s) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (X Y : ASDConfiguration.VectorField (G := S.completion)),
      ASDConfiguration.SmoothVectorField (G := S.completion) X →
      ASDConfiguration.SmoothVectorField (G := S.completion) Y →
      chartThom S s q.val
        ![mfderiv (𝓡 4) (𝓡 4)
            (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) q (X q),
          mfderiv (𝓡 4) (𝓡 4)
            (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) q (Y q)] =
        -(mvfderiv (𝓡 4) (fun p => S.angularForm p (Y p)) q (X q) -
          mvfderiv (𝓡 4) (fun p => S.angularForm p (X p)) q (Y q) -
          S.angularForm q (VectorField.mlieBracket (𝓡 4) X Y q)) / (2 * Real.pi) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro X Y hX hY
  let f := normalInverseCoordinates S s
  let a := localAngular S s
  let U := chartComplementRegion S s
  have hU : IsOpen U := chartComplementRegion_isOpen S s
  have hf : ∀ p ∈ U, ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ f p :=
    normalInverseCoordinates_smoothAt S s
  have hz : f q ∈ (S.metricData.normalCharts s).chart.source :=
    (S.metricData.normalCharts s).chart.map_target hq
  have hn := normalInverseCoordinates_off_axis S s q hq
  have ha : ContDiffAt ℝ ∞ a (f q) := localAngular_smoothAt S hS s (f q) hn
  have hc := scalarPullback_cartan (𝓡 4) a f U hU hf X Y hX hY q hq ha
  have he (Z : ASDConfiguration.VectorField (G := S.completion)) :
      (fun p => S.angularForm p (Z p)) =ᶠ[𝓝 q]
        (fun p => scalarPullback (𝓡 4) a f p (Z p)) := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact original_angular_eq_inverse_pullback S hS s p hp (Z p)
  have hd (Z : ASDConfiguration.VectorField (G := S.completion)) :
      mvfderiv (𝓡 4) (fun p => S.angularForm p (Z p)) q =
        mvfderiv (𝓡 4) (fun p => scalarPullback (𝓡 4) a f p (Z p)) q :=
    (he Z).mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
  have hCartan :
      mvfderiv (𝓡 4) (fun p => S.angularForm p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => S.angularForm p (X p)) q (Y q) -
        S.angularForm q (VectorField.mlieBracket (𝓡 4) X Y q) =
      cartan4 a (f q) (mvfderiv (𝓡 4) f q (X q)) (mvfderiv (𝓡 4) f q (Y q)) := by
    rw [hd Y,hd X,original_angular_eq_inverse_pullback S hS s q hq]
    exact hc
  calc
    chartThom S s q.val _ = localThomBilinear S.cutoff (S.metricData.normalConnections s)
        (f q) (mvfderiv (𝓡 4) f q (X q)) (mvfderiv (𝓡 4) f q (Y q)) := by
      rw [chartThom_apply,normalInverseCoordinates_derivative S s q hq (X q),
        normalInverseCoordinates_derivative S s q hq (Y q)]
      rfl
    _ = -(cartan4 a (f q) (mvfderiv (𝓡 4) f q (X q))
        (mvfderiv (𝓡 4) f q (Y q))) / (2 * Real.pi) :=
      localThom_eq_cartan4 S hS s (f q) _ _ hz hn
    _ = _ := congrArg (fun r : ℝ => -r / (2 * Real.pi)) hCartan.symm

/-- The SAME single raw tensor satisfies the literal original Cartan equation
on U intersect complement. The explicit U premise preserves the remaining
global boundary obligation. -/
theorem rawGlobalThom_original_cartan_on_union (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (X Y : ASDConfiguration.VectorField (G := S.completion)),
      ASDConfiguration.SmoothVectorField (G := S.completion) X →
      ASDConfiguration.SmoothVectorField (G := S.completion) Y →
      ∀ q : ASDGeometry.Complement S.completion, q.val ∈ normalChartRegion S →
        rawGlobalThom S q.val
          ![mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) q (X q),
            mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) q (Y q)] =
          -(mvfderiv (𝓡 4) (fun p => S.angularForm p (Y p)) q (X q) -
            mvfderiv (𝓡 4) (fun p => S.angularForm p (X p)) q (Y q) -
            S.angularForm q (VectorField.mlieBracket (𝓡 4) X Y q)) / (2 * Real.pi) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro X Y hX hY q hq
  obtain ⟨s,hs⟩ := mem_iUnion.mp hq
  have ht := congrArg
    (fun (T : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 4) q.val) ℝ) =>
      T ![mfderiv (𝓡 4) (𝓡 4)
            (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) q (X q),
          mfderiv (𝓡 4) (𝓡 4)
            (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) q (Y q)])
    (rawGlobalThom_eq_chart S hS s q.val hs)
  exact ht.trans (chartThom_original_cartan S hS s q hs X Y hX hY)

end KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion
