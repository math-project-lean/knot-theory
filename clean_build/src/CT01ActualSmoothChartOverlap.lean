import CT01ActualSmoothChartSign
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSmoothChartOverlap
open CT01ActualSmoothChartSign
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
local notation "V" => Model 2
local notation "I2" => 𝓡 2
abbrev actualRelativeChartOverlap {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (e f : OpenPartialHomeomorph X E) := e.symm.trans f

section Euclidean
variable {Y E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]

/-- An actual overlap of two coordinate maps with proved smooth forward and
inverse maps is differentiable at the same point of their open overlap. -/
theorem smooth_actual_coordinate_overlap (e f : OpenPartialHomeomorph Y E)
    (p : Y) (he : p ∈ e.source) (hf : p ∈ f.source)
    (ei : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target)
    (ff : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f f.source) :
    DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p) := by
  let U := e.target ∩ e.symm ⁻¹' f.source
  have oU : IsOpen U := e.symm.continuousOn.isOpen_inter_preimage e.open_target f.open_source
  have pt : e p ∈ U := by
    refine ⟨e.map_source he,?_⟩
    change e.symm (e p) ∈ f.source
    rw [e.left_inv he]
    exact hf
  have cm : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (actualRelativeChartOverlap e f) U :=
    ff.comp (ei.mono inter_subset_left) (fun _ h => h.2)
  exact (contMDiffAt_iff_contDiffAt.mp (cm.contMDiffAt (oU.mem_nhds pt))).differentiableAt (by simp)

theorem canonical_native_chart_overlap_differentiable (p q a : Y)
    (hp : a ∈ (chartAt E p).source) (hq : a ∈ (chartAt E q).source) :
    DifferentiableAt ℝ (actualRelativeChartOverlap (chartAt E p) (chartAt E q)) (chartAt E p a) :=
  smooth_actual_coordinate_overlap _ _ a hp hq
    (contMDiffOn_chart_symm (I:=𝓘(ℝ,E)) (n:=∞) (x:=p))
    (contMDiffOn_chart (I:=𝓘(ℝ,E)) (n:=∞) (x:=q))

end Euclidean
section Calibrated
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
/-- Original signed chart law + the two actual chart calibration determinants
force positivity of the recalibrated ACTUAL overlap. The proof identifies the
transition on an open germ before taking the Fréchet derivative. -/
theorem form_calibrated_overlap_positive
    (e f c d : OpenPartialHomeomorph X E) (p : X)
    (he : p ∈ e.source) (_hf : p ∈ f.source) (hc : p ∈ c.source) (_hd : p ∈ d.source)
    (u v : E → E) (hu : ∀ q, c q = u (e q)) (hv : ∀ q, d q = v (f q))
    (du : DifferentiableAt ℝ u (e p)) (dv : DifferentiableAt ℝ v (f p))
    (de : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (dc : DifferentiableAt ℝ (actualRelativeChartOverlap c d) (c p))
    (α β : ℝ)
    (a : 0 < (fderiv ℝ u (e p)).det * α) (b : 0 < (fderiv ℝ v (f p)).det * β)
    (o : α = β * (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det) :
    0 < (fderiv ℝ (actualRelativeChartOverlap c d) (c p)).det := by
  let L := actualRelativeChartOverlap e f
  let M := actualRelativeChartOverlap c d
  have l0 : L (e p) = f p := congrArg f (e.left_inv he)
  have psrc : e p ∈ e.target ∩ e.symm ⁻¹' c.source :=
    ⟨e.map_source he,by change e.symm (e p) ∈ c.source; rwa [e.left_inv he]⟩
  have openG : IsOpen (e.target ∩ e.symm ⁻¹' c.source) :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target c.open_source
  have eg : (fun x => M (u x)) =ᶠ[𝓝 (e p)] (fun x => v (L x)) := by
    filter_upwards [openG.mem_nhds psrc] with x hx
    have a1 : u x = c (e.symm x) := by
      rw [hu,e.right_inv hx.1]
    rw [a1]
    change d (c.symm (c (e.symm x))) = v (f (e.symm x))
    rw [c.left_inv hx.2,hv]
  have hL : HasFDerivAt L (fderiv ℝ L (e p)) (e p) := de.hasFDerivAt
  have hM : HasFDerivAt M (fderiv ℝ M (c p)) (u (e p)) := (hu p) ▸ dc.hasFDerivAt
  have hV : HasFDerivAt v (fderiv ℝ v (f p)) (L (e p)) := l0.symm ▸ dv.hasFDerivAt
  have h1 := (hM.comp (e p) du.hasFDerivAt).congr_of_eventuallyEq eg.symm
  have h2 := hV.comp (e p) hL
  have lin := h1.unique h2
  have detEq := congrArg ContinuousLinearMap.det lin
  change LinearMap.det ((fderiv ℝ M (c p)).toLinearMap.comp (fderiv ℝ u (e p)).toLinearMap) =
    LinearMap.det ((fderiv ℝ v (f p)).toLinearMap.comp (fderiv ℝ L (e p)).toLinearMap) at detEq
  rw [LinearMap.det_comp,LinearMap.det_comp] at detEq
  let A := (fderiv ℝ u (e p)).det
  let B := (fderiv ℝ v (f p)).det
  let C := (fderiv ℝ L (e p)).det
  let D := (fderiv ℝ M (c p)).det
  change D * A = B * C at detEq
  change α = β * C at o
  have cn : C ≠ 0 := by
    intro h;rw [o,h,mul_zero,mul_zero] at a;exact (lt_irrefl _ a)
  have hpos := mul_pos b (sq_pos_of_ne_zero cn)
  change 0 < (B*β)*C ^ 2 at hpos
  have zz : D*(A*α) = (B*β)*C ^ 2 := by rw [o];linear_combination (β*C)*detEq
  rw [←zz] at hpos
  exact pos_of_mul_pos_left hpos (le_of_lt a)

end Calibrated
section Surface
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I2 ∞ Y] [T2Space Y]
theorem orderedPlaneMatrixDet (L : V →L[ℝ] V) :
    (Matrix.det (fun i j : Fin 2 => L (EuclideanSpace.basisFun (Fin 2) ℝ j) i)) = L.det := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hh := LinearMap.det_toMatrix b L.toLinearMap
  rw [←show LinearMap.det L.toLinearMap = L.det from rfl,←hh]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply,b,OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
theorem surfaceParam_clock (O : SmoothOrientation (n:=2) Y) (p : Y) (f : V → Y) (z : V)
    (df : MDifferentiableAt I2 I2 f z) (hz : f z ∈ (extChartAt I2 p).source) :
    nativeOrientationParameterCoefficient O f z = physicalSurfaceChartCoefficient O p (f z) *
      (fderiv ℝ ((extChartAt I2 p) ∘ f) z).det := by
  rw [nativeOrientationParameterCoefficient_fixedChart O p f z df hz,orderedPlaneMatrixDet]
  rfl
theorem nativeSurfaceJacobian (O : SmoothOrientation (n:=2) Y) (j k p : Y)
    (jp : p ∈ (chartAt V j).source) (kp : p ∈ (chartAt V k).source) :
    physicalSurfaceChartCoefficient O j p =
      physicalSurfaceChartCoefficient O k p * (fderiv ℝ (actualRelativeChartOverlap (chartAt V j) (chartAt V k)) (chartAt V j p)).det := by
  let e := chartAt V j
  let z := e p
  have tz : z ∈ e.target := e.map_source jp
  have df : MDifferentiableAt I2 I2 e.symm z :=
    ((contMDiffOn_chart_symm (I:=I2) (n:=∞) (x:=j)).contMDiffAt (e.open_target.mem_nhds tz)).mdifferentiableAt (by simp)
  have jj : e.symm z ∈ (extChartAt I2 j).source := by rw [e.left_inv jp,extChartAt_source];exact jp
  have kk : e.symm z ∈ (extChartAt I2 k).source := by rw [e.left_inv jp,extChartAt_source];exact kp
  have eq := (surfaceParam_clock O j e.symm z df jj).symm.trans (surfaceParam_clock O k e.symm z df kk)
  rw [show e.symm z = p from e.left_inv jp] at eq
  have idloc : (fun w => extChartAt I2 j (e.symm w)) =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨e.target,e.open_target.mem_nhds tz,fun w hw => e.right_inv hw⟩
  have der := idloc.fderiv_eq (𝕜:=ℝ)
  change fderiv ℝ (extChartAt I2 j ∘ e.symm) z = _ at der
  rw [der,fderiv_id] at eq
  simpa [ContinuousLinearMap.det] using eq

def correctedSurfaceChart (p : Y) (R : V ≃L[ℝ] V) : OpenPartialHomeomorph Y V :=
  (chartAt V p).trans R.toHomeomorph.toOpenPartialHomeomorph

theorem correctedSurfaceChart_source (p y : Y) (R : V ≃L[ℝ] V)
    (h : y ∈ (chartAt V p).source) : y ∈ (correctedSurfaceChart p R).source :=
  ⟨h,trivial⟩

theorem correctedSurfaceChart_overlap (O : SmoothOrientation (n:=2) Y)
    (j p : Y) (R : V ≃L[ℝ] V) (jp : p ∈ (chartAt V j).source)
    (pos : 0 < R.toContinuousLinearMap.det * physicalSurfaceChartCoefficient O j p) :
    let e := correctedSurfaceChart j R
    let f := surfacePointChart O p
    DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p) ∧
      0 < (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det := by
  let e := correctedSurfaceChart j R
  let S := surfacePointCorrection O p
  let f := surfacePointChart O p
  have he : p ∈ e.source := correctedSurfaceChart_source j p R jp
  have hf : p ∈ f.source := surfacePointChart_source O p
  have es : ContMDiffOn I2 I2 ∞ e.symm e.target := by
    have hmaps : MapsTo (R.symm : V → V) e.target (chartAt V j).target := fun _ h => h.2
    exact (contMDiffOn_chart_symm (I:=I2) (n:=∞) (x:=j)).comp
      R.symm.contDiff.contMDiff.contMDiffOn hmaps
  have ff : ContMDiffOn I2 I2 ∞ f f.source := by
    apply S.contDiff.contMDiff.comp_contMDiffOn
    exact (contMDiffOn_chart (I:=I2) (n:=∞) (x:=p)).mono inter_subset_left
  have dd := smooth_actual_coordinate_overlap e f p he hf es ff
  refine ⟨dd,?_⟩
  refine form_calibrated_overlap_positive (chartAt V j) (chartAt V p) e f p
    jp (mem_chart_source _ _) he hf R S (fun _ => rfl) (fun _ => rfl)
    R.differentiableAt S.differentiableAt
    (canonical_native_chart_overlap_differentiable j p p jp (mem_chart_source _ _)) dd _ _ ?_ ?_
    (nativeSurfaceJacobian O j p p jp (mem_chart_source _ _))
  · change 0 < (fderiv ℝ (⇑R.toContinuousLinearMap) (chartAt V j p)).det * _
    rw [R.toContinuousLinearMap.fderiv]
    exact pos
  · change 0 < (fderiv ℝ (⇑S.toContinuousLinearMap) (chartAt V p p)).det * _
    rw [S.toContinuousLinearMap.fderiv]
    exact surfacePointCorrection_pos O p

theorem uniformPositiveSurfaceWindow (O : SmoothOrientation (n:=2) Y) (j : Y) :
    ∃ (e : OpenPartialHomeomorph Y V) (U : Set Y), IsOpen U ∧ j ∈ U ∧ U ⊆ e.source ∧
      ∀ p ∈ U, DifferentiableAt ℝ (actualRelativeChartOverlap e (surfacePointChart O p)) (e p) ∧
        0 < (fderiv ℝ (actualRelativeChartOverlap e (surfacePointChart O p)) (e p)).det := by
  obtain ⟨U,op,hj,inc,R,_,pR⟩ := actualOrientationCoefficientWindow O j
  have rn : R.det ≠ 0 := fun hn => by
    have hp := pR j hj
    rw [hn,zero_mul] at hp
    exact (lt_irrefl _ hp)
  let L := R.toContinuousLinearEquivOfDetNeZero rn
  refine ⟨correctedSurfaceChart j L,U,op,hj,?_,?_⟩
  · exact fun p hp => correctedSurfaceChart_source j p L (inc hp)
  · exact fun p hp => correctedSurfaceChart_overlap O j p L (inc hp) (pR p hp)
end Surface

#print axioms nativeSurfaceJacobian
#print axioms correctedSurfaceChart_overlap
#print axioms uniformPositiveSurfaceWindow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSmoothChartOverlap
