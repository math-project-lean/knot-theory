import KnotHolonomy.Geometry.SurfaceCriticalAttachmentTopology
import KnotHolonomy.Geometry.SurfaceRegularSublevelAtlas
import KnotHolonomy.Geometry.StandardDiskAmbientSmooth
import KnotHolonomy.Geometry.StandardDiskImmersion
import KnotHolonomy.Family.StandardUnknotDisk
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual smooth rounded local cells and their original native seams. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
universe u v w z
namespace KnotHolonomy.Geometry.SurfaceRoundedHandleSeams
open SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularLevelAtlas
open SurfaceCriticalHandleModification SurfaceRegularSublevelAtlas
local instance interval_fact : Fact ((-1:ℝ)<1) := ⟨by norm_num⟩

/-- The public CLM converts the product norm to the actual L² plane. -/
@[simp] theorem pair_zero (p : ℝ × ℝ) : pairPlaneEquiv p 0 = p.1 := by
  have h := pairPlaneEquiv.symm_apply_apply p
  change ((pairPlaneEquiv p) 0, (pairPlaneEquiv p) 1) = p at h
  exact congrArg Prod.fst h
@[simp] theorem pair_one (p : ℝ × ℝ) : pairPlaneEquiv p 1 = p.2 := by
  have h := pairPlaneEquiv.symm_apply_apply p
  change ((pairPlaneEquiv p) 0, (pairPlaneEquiv p) 1) = p at h
  exact congrArg Prod.snd h
@[simp] theorem pair_coordinates (p : Plane) : pairPlaneEquiv (p 0,p 1)=p := by
  ext i
  fin_cases i <;> simp

theorem plane_norm_squared (p : Plane) : ‖p‖^2=p 0^2+p 1^2 := by
  simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq p

@[simp] theorem gamma_norm (z : Circle) : ‖γ z‖=1 :=
  KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_norm z

/-- Actual positive radius of the frozen smooth profile. -/
def profileRadius (ε u : ℝ) : ℝ := Real.sqrt (B ε u)
theorem profileRadius_pos (ε : ℝ) (hε : 0<ε) (u : ℝ) : 0<profileRadius ε u :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le hε (B_bounds ε hε u).1)
@[fun_prop] theorem profileRadius_smooth (ε : ℝ) (hε : 0<ε) :
    ContDiff ℝ ∞ (profileRadius ε) :=
  (B_contDiff ε).sqrt (fun u => (lt_of_lt_of_le hε (B_bounds ε hε u).1).ne')
@[simp] theorem profileRadius_sq (ε : ℝ) (hε : 0<ε) (u : ℝ) :
    profileRadius ε u ^ 2 = B ε u :=
  Real.sq_sqrt ((B_bounds ε hε u).1.trans' hε.le)

/-- Global actual strip coordinates, defined on the whole Euclidean plane. -/
def stripAmbient (ε : ℝ) (p : Plane) : Plane :=
  pairPlaneEquiv (p 0, p 1*profileRadius ε (p 0))
def stripAmbientInverse (ε : ℝ) (p : Plane) : Plane :=
  pairPlaneEquiv (p 0,p 1/profileRadius ε (p 0))
@[fun_prop] theorem stripAmbient_smooth (ε : ℝ) (hε : 0<ε) :
    ContDiff ℝ ∞ (stripAmbient ε) := by
  have h0 : ContDiff ℝ ∞ (fun p : Plane => p 0) := (coordinateCovector 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun p : Plane => p 1) := (coordinateCovector 1).contDiff
  exact pairPlaneEquiv.contDiff.comp (h0.prodMk (h1.mul ((profileRadius_smooth ε hε).comp h0)))
@[fun_prop] theorem stripAmbientInverse_smooth (ε : ℝ) (hε : 0<ε) :
    ContDiff ℝ ∞ (stripAmbientInverse ε) := by
  have h0 : ContDiff ℝ ∞ (fun p : Plane => p 0) := (coordinateCovector 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun p : Plane => p 1) := (coordinateCovector 1).contDiff
  exact pairPlaneEquiv.contDiff.comp (h0.prodMk
    (h1.div ((profileRadius_smooth ε hε).comp h0) (fun p => (profileRadius_pos ε hε (p 0)).ne')))

theorem stripAmbient_leftInverse (ε : ℝ) (hε : 0<ε) :
    LeftInverse (stripAmbientInverse ε) (stripAmbient ε) := by
  intro p
  simp [stripAmbient,stripAmbientInverse,(profileRadius_pos ε hε (p 0)).ne']
theorem stripAmbient_rightInverse (ε : ℝ) (hε : 0<ε) :
    RightInverse (stripAmbientInverse ε) (stripAmbient ε) := by
  intro p
  simp [stripAmbient,stripAmbientInverse,(profileRadius_pos ε hε (p 0)).ne']

/-- Genuine global native diffeomorphism; no local inverse certificate is input. -/
def stripDiffeomorph (ε : ℝ) (hε : 0<ε) :
    Diffeomorph ordinaryModel ordinaryModel Plane Plane ∞ where
  toEquiv := ⟨stripAmbient ε,stripAmbientInverse ε,
    stripAmbient_leftInverse ε hε,stripAmbient_rightInverse ε hε⟩
  contMDiff_toFun := (stripAmbient_smooth ε hε).contMDiff
  contMDiff_invFun := (stripAmbientInverse_smooth ε hε).contMDiff

/-- Actual differentiation of a constructed smooth left inverse proves rank. -/
theorem derivative_injective_of_leftInverse (F G : Plane → Plane)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hL : LeftInverse G F)
    (p : Plane) : Injective (fderiv ℝ F p) := by
  have hComp : fderiv ℝ G (F p) ∘L fderiv ℝ F p = ContinuousLinearMap.id ℝ Plane := by
    rw [← fderiv_comp p (hG.differentiable (by simp) (F p)) (hF.differentiable (by simp) p)]
    have hEq : G ∘ F = id := funext hL
    rw [hEq,fderiv_id]
  intro v w h
  have hv := congrArg (fun L : Plane →L[ℝ] Plane => L v) hComp
  have hw := congrArg (fun L : Plane →L[ℝ] Plane => L w) hComp
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hv hw
  rw [h] at hv
  exact hv.symm.trans hw

theorem stripAmbient_fderiv_injective (ε : ℝ) (hε : 0<ε) (p : Plane) :
    Injective (fderiv ℝ (stripAmbient ε) p) :=
  derivative_injective_of_leftInverse _ _ (stripAmbient_smooth ε hε)
    (stripAmbientInverse_smooth ε hε) (stripAmbient_leftInverse ε hε) p

/-- Literal coordinate determinant of the actual linear map in the ordered L² standard plane frame. -/
def planeLinearDet (L : Plane→L[ℝ]Plane) : ℝ :=
  (L (pairPlaneEquiv (1,0))) 0*(L (pairPlaneEquiv (0,1))) 1-
    (L (pairPlaneEquiv (0,1))) 0*(L (pairPlaneEquiv (1,0))) 1

def planeJacobian (F : Plane→Plane) (p : Plane) : ℝ := planeLinearDet (fderiv ℝ F p)

def triangularPlaneMap (f g : ℝ→ℝ) (p : Plane) : Plane :=
  pairPlaneEquiv (f (p 0),p 1*g (p 0))

theorem triangularPlaneMap_jacobian (f g : ℝ→ℝ) (p : Plane) (a b : ℝ)
    (hf : HasDerivAt f a (p 0)) (hg : HasDerivAt g b (p 0)) :
    planeJacobian (triangularPlaneMap f g) p=a*g (p 0) := by
  have h0 := hf.comp_hasFDerivAt p (coordinateCovector 0).hasFDerivAt
  have h1 := hg.comp_hasFDerivAt p (coordinateCovector 0).hasFDerivAt
  have hy := (coordinateCovector 1).hasFDerivAt.mul h1
  have he := pairPlaneEquiv.hasFDerivAt.comp p (h0.prodMk hy)
  have hdf : fderiv ℝ (triangularPlaneMap f g) p=
      pairPlaneEquiv.toContinuousLinearMap.comp
        ((a • coordinateCovector 0).prod
          (p 1 • (b • coordinateCovector 0)+g (p 0) • coordinateCovector 1)) := by
    change fderiv ℝ (fun x:Plane=>pairPlaneEquiv (f (x 0),x 1*g (x 0))) p=_
    simpa [coordinateCovector,Function.comp_def] using he.fderiv
  rw [planeJacobian,hdf]
  simp [planeLinearDet,coordinateCovector]

theorem stripAmbient_jacobian (ε : ℝ) (hε : 0<ε) (p : Plane) :
    planeJacobian (stripAmbient ε) p=profileRadius ε (p 0) := by
  change planeJacobian (triangularPlaneMap id (profileRadius ε)) p=profileRadius ε (p 0)
  simpa only [one_mul] using
    triangularPlaneMap_jacobian id (profileRadius ε) p 1 _ (hasDerivAt_id _)
      ((profileRadius_smooth ε hε).differentiable (by simp) _).hasDerivAt

theorem stripAmbient_jacobian_pos (ε : ℝ) (hε : 0<ε) (p : Plane) :
    0<planeJacobian (stripAmbient ε) p := by
  rw [stripAmbient_jacobian ε hε]
  exact profileRadius_pos ε hε (p 0)

/-- Actual ordered L² plane frame decomposition, with no norm identification. -/
theorem plane_basis_decompose (w : Plane) :
    w=w 0 • pairPlaneEquiv (1,0)+w 1 • pairPlaneEquiv (0,1) := by
  ext i
  fin_cases i <;> simp [PiLp.add_apply,PiLp.smul_apply]

theorem planeLinearDet_comp (L K : Plane→L[ℝ]Plane) :
    planeLinearDet (L.comp K)=planeLinearDet L*planeLinearDet K := by
  unfold planeLinearDet
  simp only [ContinuousLinearMap.comp_apply]
  rw [plane_basis_decompose (K (pairPlaneEquiv (1,0))),
    plane_basis_decompose (K (pairPlaneEquiv (0,1)))]
  simp only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,pair_zero,pair_one]
  ring

theorem planeJacobian_comp (F G : Plane→Plane) (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (p : Plane) :
    planeJacobian (F∘G) p=planeJacobian F (G p)*planeJacobian G p := by
  rw [planeJacobian,fderiv_comp p (hF.differentiable (by simp) (G p))
    (hG.differentiable (by simp) p),planeLinearDet_comp]
  rfl

def horizontalPlaneMap (g : ℝ→ℝ) (p : Plane) : Plane :=
  pairPlaneEquiv (p 0*g (p 1),p 1)

theorem horizontalPlaneMap_jacobian (g : ℝ→ℝ) (p : Plane) (b : ℝ)
    (hg : HasDerivAt g b (p 1)) : planeJacobian (horizontalPlaneMap g) p=g (p 1) := by
  have h1 := hg.comp_hasFDerivAt p (coordinateCovector 1).hasFDerivAt
  have hx := (coordinateCovector 0).hasFDerivAt.mul h1
  have he := pairPlaneEquiv.hasFDerivAt.comp p (hx.prodMk (coordinateCovector 1).hasFDerivAt)
  have hdf : fderiv ℝ (horizontalPlaneMap g) p=
      pairPlaneEquiv.toContinuousLinearMap.comp
        ((p 0 • (b • coordinateCovector 1)+g (p 1) • coordinateCovector 0).prod
          (coordinateCovector 1)) := by
    change fderiv ℝ (fun x:Plane=>pairPlaneEquiv (x 0*g (x 1),x 1)) p=_
    simpa [coordinateCovector,Function.comp_def] using he.fderiv
  rw [planeJacobian,hdf]
  simp [planeLinearDet,coordinateCovector]

/-- Literal ordered(radial-clock,angle) coordinate determinant; no global surface orientation is assumed. -/
def radialAngularMap (ρ : ℝ→ℝ) (p : Plane) : Plane :=
  pairPlaneEquiv (ρ (p 0)*Real.cos (p 1),ρ (p 0)*Real.sin (p 1))

theorem radialAngularMap_jacobian (ρ : ℝ→ℝ) (p : Plane) (a : ℝ)
    (hρ : HasDerivAt ρ a (p 0)) : planeJacobian (radialAngularMap ρ) p=a*ρ (p 0) := by
  have hr := hρ.comp_hasFDerivAt p (coordinateCovector 0).hasFDerivAt
  have hc := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p (coordinateCovector 1).hasFDerivAt
  have hs := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p (coordinateCovector 1).hasFDerivAt
  have he := pairPlaneEquiv.hasFDerivAt.comp p ((hr.mul hc).prodMk (hr.mul hs))
  have hd : fderiv ℝ (radialAngularMap ρ) p=
      pairPlaneEquiv.toContinuousLinearMap.comp
        ((-(ρ (p 0) • (Real.sin (p 1) • coordinateCovector 1))+Real.cos (p 1) • (a • coordinateCovector 0)).prod
          (ρ (p 0) • (Real.cos (p 1) • coordinateCovector 1)+Real.sin (p 1) • (a • coordinateCovector 0))) := by
    change fderiv ℝ (fun x:Plane=>pairPlaneEquiv
      (ρ (x 0)*Real.cos (x 1),ρ (x 0)*Real.sin (x 1))) p=_
    simpa [coordinateCovector,Function.comp_def] using he.fderiv
  rw [planeJacobian,hd]
  simp [planeLinearDet,coordinateCovector]
  linear_combination (a*ρ (p 0))*Real.sin_sq_add_cos_sq (p 1)

def capPolarMap (ε : ℝ) : Plane→Plane := radialAngularMap (fun h=>Real.sqrt (ε+h))
theorem capPolarMap_jacobian (ε : ℝ) (p : Plane) (hpos : 0<ε+p 0) :
    planeJacobian (capPolarMap ε) p=1/2 := by
  have hr : HasDerivAt (fun h:ℝ=>Real.sqrt (ε+h)) (1/(2*Real.sqrt (ε+p 0))) (p 0) :=
    by simpa only [Pi.add_apply,id_eq,zero_add] using
      ((hasDerivAt_const (p 0) ε).add (hasDerivAt_id (p 0))).sqrt hpos.ne'
  rw [capPolarMap,radialAngularMap_jacobian _ p _ hr]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

def birthPolarMap (ε : ℝ) : Plane→Plane :=
  radialAngularMap (fun s=>Real.sqrt (2*ε)*(1-s))
theorem birthPolarMap_jacobian (ε : ℝ) (hε : 0<ε) (p : Plane) :
    planeJacobian (birthPolarMap ε) p= -2*ε*(1-p 0) := by
  have ha : HasDerivAt (fun s:ℝ=>1-s) (-1) (p 0) := by
    (convert (hasDerivAt_id (p 0)).const_sub (1:ℝ) using 1; simp only [id_eq])
  have hr : HasDerivAt (fun s:ℝ=>Real.sqrt (2*ε)*(1-s)) (-Real.sqrt (2*ε)) (p 0) := by
    simpa only [mul_neg_one] using ha.const_mul (Real.sqrt (2*ε))
  rw [birthPolarMap,radialAngularMap_jacobian _ p _ hr]
  calc
    _= -(Real.sqrt (2*ε))^2*(1-p 0) := by ring
    _= -2*ε*(1-p 0) := by rw [Real.sq_sqrt (show 0≤2*ε by positivity)]; ring

/-- Compact band clock and its genuine open end padding. -/
def tau (ε : ℝ) : ℝ := Real.sqrt (5*ε/2)
def endWidth (ε : ℝ) : ℝ := (tau ε-Real.sqrt (9*ε/4))/2
theorem tau_pos (ε : ℝ) (hε : 0<ε) : 0<tau ε := Real.sqrt_pos.mpr (by positivity)
theorem tau_sq (ε : ℝ) (hε : 0<ε) : tau ε^2=5*ε/2 := Real.sq_sqrt (by positivity)
theorem tailRoot_lt_tau (ε : ℝ) (hε : 0<ε) : Real.sqrt (9*ε/4)<tau ε :=
  Real.sqrt_lt_sqrt (by positivity) (by linarith)
theorem endWidth_pos (ε : ℝ) (hε : 0<ε) : 0<endWidth ε := by
  exact div_pos (sub_pos.mpr (tailRoot_lt_tau ε hε)) (by norm_num)

/-- Literal compact rectangle in genuine product corner coordinates. -/
def bandCoord (ε : ℝ) (z : Rect) : Plane :=
  pairPlaneEquiv (tau ε*(z.1:ℝ),(z.2:ℝ)*profileRadius ε (tau ε*(z.1:ℝ)))

/-- Independent smooth formula of the actual rounded raw characteristic cell. -/
def correctedCoord (ε : ℝ) (z : Rect) : Plane :=
  pairPlaneEquiv ((z.1:ℝ)*Real.sqrt (ε*(1+(z.2:ℝ)^2)),
    (z.2:ℝ)*profileRadius ε ((z.1:ℝ)*Real.sqrt (ε*(1+(z.2:ℝ)^2))))


/-- Literal interval bounds are used at both closed endpoints. -/
theorem interval_sq_le_one (t : J) : (t:ℝ)^2≤1 := by
  have h : 0≤(1-(t:ℝ))*(1+(t:ℝ)) :=
    mul_nonneg (by linarith [t.property.2]) (by linarith [t.property.1])
  nlinarith

theorem interval_abs_le_one (t : J) : |(t:ℝ)|≤1 :=
  abs_le.mpr t.property

theorem bandCoord_bounds (ε : ℝ) (hε : 0<ε) (z : Rect) :
    |bandCoord ε z 0|≤tau ε ∧ bandCoord ε z 1^2≤B ε (bandCoord ε z 0) := by
  have hTau := tau_pos ε hε
  have hB := (B_bounds ε hε (tau ε*(z.1:ℝ))).1
  have hY := interval_sq_le_one z.2
  constructor
  · simp only [bandCoord,pair_zero,abs_mul,abs_of_pos hTau]
    exact (mul_le_mul_of_nonneg_left (interval_abs_le_one z.1) hTau.le).trans_eq (mul_one _)
  · simp only [bandCoord,pair_zero,pair_one,mul_pow,profileRadius_sq ε hε]
    nlinarith

def bandCoordinateInverse (ε : ℝ) (hε : 0<ε) (p : Plane)
    (hU : |p 0|≤tau ε) (hV : p 1^2≤B ε (p 0)) : Rect := by
  have hTau := tau_pos ε hε
  have hR := profileRadius_pos ε hε (p 0)
  have hRsq := profileRadius_sq ε hε (p 0)
  have hu := abs_le.mp hU
  have hvLow : -profileRadius ε (p 0)≤p 1 := by nlinarith [sq_nonneg (p 1+profileRadius ε (p 0))]
  have hvHigh : p 1≤profileRadius ε (p 0) := by nlinarith [sq_nonneg (p 1-profileRadius ε (p 0))]
  exact (⟨p 0/tau ε,⟨(le_div_iff₀ hTau).mpr (by linarith),
    (div_le_iff₀ hTau).mpr (by simpa using hu.2)⟩⟩,
    ⟨p 1/profileRadius ε (p 0),⟨(le_div_iff₀ hR).mpr (by linarith),
      (div_le_iff₀ hR).mpr (by simpa using hvHigh)⟩⟩)

theorem bandCoord_coordinateInverse (ε : ℝ) (hε : 0<ε) (p : Plane)
    (hU : |p 0|≤tau ε) (hV : p 1^2≤B ε (p 0)) :
    bandCoord ε (bandCoordinateInverse ε hε p hU hV)=p := by
  have hTau := (tau_pos ε hε).ne'
  have hR := (profileRadius_pos ε hε (p 0)).ne'
  have hu : tau ε*(p 0/tau ε)=p 0 := by field_simp
  have he : bandCoord ε (bandCoordinateInverse ε hε p hU hV)=pairPlaneEquiv (p 0,p 1) := by
    unfold bandCoord
    apply congrArg pairPlaneEquiv
    dsimp only [bandCoordinateInverse]
    apply Prod.ext
    · exact hu
    · rw [hu]
      exact div_mul_cancel₀ _ hR
  exact he.trans (pair_coordinates p)

theorem bandCoord_range (ε : ℝ) (hε : 0<ε) :
    range (bandCoord ε)={p : Plane | |p 0|≤tau ε ∧ p 1^2≤B ε (p 0)} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact bandCoord_bounds ε hε z
  · intro hp
    exact ⟨bandCoordinateInverse ε hε p hp.1 hp.2,
      bandCoord_coordinateInverse ε hε p hp.1 hp.2⟩

theorem bandCoord_injective (ε : ℝ) (hε : 0<ε) : Injective (bandCoord ε) := by
  intro z w h
  have hx := congrArg (fun p : Plane => p 0) h
  simp only [bandCoord,pair_zero] at hx
  have hxVal : (z.1:ℝ)=(w.1:ℝ) := mul_left_cancel₀ (tau_pos ε hε).ne' hx
  have hy := congrArg (fun p : Plane => p 1) h
  simp only [bandCoord,pair_one,hxVal] at hy
  have hyVal : (z.2:ℝ)=(w.2:ℝ) := mul_right_cancel₀ (profileRadius_pos ε hε _).ne' hy
  exact Prod.ext (Subtype.ext hxVal) (Subtype.ext hyVal)

/-- Whole closed-band bound, including all four corners. -/
theorem bandCoord_norm_sq_bound (ε : ℝ) (hε : 0<ε) (z : Rect) :
    ‖bandCoord ε z‖^2≤33*ε/8 := by
  have hτ := tau_sq ε hε
  have hx := interval_sq_le_one z.1
  have hB := (smoothMax_bounds (ε/4) (by positivity)
    ((tau ε*(z.1:ℝ))^2-ε) ε).2
  have hU : (tau ε*(z.1:ℝ))^2≤5*ε/2 := by
    rw [mul_pow]
    nlinarith
  have hMax : max ((tau ε*(z.1:ℝ))^2-ε) ε≤3*ε/2 :=
    max_le (by linarith) (by linarith)
  have hv := (bandCoord_bounds ε hε z).2
  rw [plane_norm_squared]
  simp only [bandCoord,pair_zero,pair_one] at hv ⊢
  change B ε (tau ε*(z.1:ℝ))≤max ((tau ε*(z.1:ℝ))^2-ε) ε+ε/4/2 at hB
  nlinarith

theorem bandCoord_contMDiff (ε : ℝ) (hε : 0<ε) :
    ContMDiff rectModel ordinaryModel ∞ (bandCoord ε) := by
  have hx : ContMDiff rectModel 𝓘(ℝ) ∞ (fun z : Rect => (z.1:ℝ)) :=
    (contMDiff_subtypeVal_Icc (x:=(-1:ℝ)) (y:=1)).comp contMDiff_fst
  have hy : ContMDiff rectModel 𝓘(ℝ) ∞ (fun z : Rect => (z.2:ℝ)) :=
    (contMDiff_subtypeVal_Icc (x:=(-1:ℝ)) (y:=1)).comp contMDiff_snd
  have hu := (contMDiff_const (c:=tau ε)).mul hx
  have hr := (profileRadius_smooth ε hε).contMDiff.comp hu
  exact pairPlaneEquiv.contDiff.contMDiff.comp (hu.prodMk_space (hy.mul hr))

theorem correctedCoord_contMDiff (ε : ℝ) (hε : 0<ε) :
    ContMDiff rectModel ordinaryModel ∞ (correctedCoord ε) := by
  have hx : ContMDiff rectModel 𝓘(ℝ) ∞ (fun z : Rect => (z.1:ℝ)) :=
    (contMDiff_subtypeVal_Icc (x:=(-1:ℝ)) (y:=1)).comp contMDiff_fst
  have hy : ContMDiff rectModel 𝓘(ℝ) ∞ (fun z : Rect => (z.2:ℝ)) :=
    (contMDiff_subtypeVal_Icc (x:=(-1:ℝ)) (y:=1)).comp contMDiff_snd
  have hA : ContMDiff rectModel 𝓘(ℝ) ∞
      (fun z : Rect => Real.sqrt (ε*(1+(z.2:ℝ)^2))) := by
    have ha : ContMDiff rectModel 𝓘(ℝ) ∞ (fun z : Rect => ε*(1+(z.2:ℝ)^2)) :=
      (contMDiff_const (c:=ε)).mul ((contMDiff_const (c:=(1:ℝ))).add (hy.pow 2))
    intro z
    exact (Real.contDiffAt_sqrt (by positivity : ε*(1+(z.2:ℝ)^2)≠0)).contMDiffAt.comp z (ha z)
  have hu := hx.mul hA
  have hr := (profileRadius_smooth ε hε).contMDiff.comp hu
  exact pairPlaneEquiv.contDiff.contMDiff.comp (hu.prodMk_space (hy.mul hr))


/-- The WHOLE corrected Rect satisfies the actual rounded profile, including all corners. -/
theorem correctedCoord_bounds (ε : ℝ) (hε : 0<ε) (z : Rect) :
    (correctedCoord ε z) 0^2≤2*ε ∧
      (correctedCoord ε z) 1^2≤B ε ((correctedCoord ε z) 0) := by
  have hx := interval_sq_le_one z.1
  have hy := interval_sq_le_one z.2
  have harg : 0≤ε*(1+(z.2:ℝ)^2) := by positivity
  have hu : (correctedCoord ε z) 0^2=(z.1:ℝ)^2*(ε*(1+(z.2:ℝ)^2)) := by
    simp only [correctedCoord,pair_zero,mul_pow,Real.sq_sqrt harg]
  have hv : (correctedCoord ε z) 1^2=(z.2:ℝ)^2*B ε ((correctedCoord ε z) 0) := by
    simp only [correctedCoord,pair_zero,pair_one,mul_pow,profileRadius_sq ε hε]
  constructor
  · rw [hu]
    nlinarith [mul_le_mul_of_nonneg_right hx harg]
  · rw [hv]
    nlinarith [mul_le_mul_of_nonneg_right hy ((B_bounds ε hε ((correctedCoord ε z) 0)).1.trans' hε.le)]

theorem correctedCoord_norm_sq_bound (ε : ℝ) (hε : 0<ε) (z : Rect) :
    ‖correctedCoord ε z‖^2≤25*ε/8 := by
  have hb := correctedCoord_bounds ε hε z
  have hm := (smoothMax_bounds (ε/4) (by positivity)
    ((correctedCoord ε z) 0^2-ε) ε).2
  change B ε ((correctedCoord ε z) 0)≤
    max ((correctedCoord ε z) 0^2-ε) ε+ε/4/2 at hm
  have hmax : max ((correctedCoord ε z) 0^2-ε) ε≤ε :=
    max_le (by linarith [hb.1]) le_rfl
  rw [plane_norm_squared]
  linarith [hb.1,hb.2]

/-- SAME closed endpoint matching coordinates: raw cell plus closed rounded strips. -/
def closedRoundedStrips (ε : ℝ) : Set Plane :=
  {w | 7*ε/4≤w 0^2 ∧ w 0^2≤9*ε/4 ∧
    max (w 0^2-ε) ε≤w 1^2 ∧ w 1^2≤B ε (w 0)}

def endpointCellCoordinates (idx : Fin 3) (ε : ℝ) : Set Plane :=
  if idx.val=0 then Metric.closedBall 0 (Real.sqrt (2*ε))
  else if idx.val=1 then range (rawCoord ε)∪closedRoundedStrips ε
  else Metric.closedBall 0 (Real.sqrt ε)

theorem correctedCoord_mem_endpointCell (ε : ℝ) (hε : 0<ε) (z : Rect) :
    correctedCoord ε z∈endpointCellCoordinates 1 ε := by
  simp only [endpointCellCoordinates,Fin.val_one,one_ne_zero,ite_false,ite_true]
  let w := correctedCoord ε z
  have hb := correctedCoord_bounds ε hε z
  by_cases hv : w 1^2≤ε
  · left
    have hy := interval_sq_le_one z.2
    have hx := interval_sq_le_one z.1
    have ha : 0≤ε*(1+(z.2:ℝ)^2) := by positivity
    have hs := (B_bounds ε hε (w 0)).1
    have hu : w 0^2≤ε*(1+(z.2:ℝ)^2) := by
      dsimp only [w]
      simp only [correctedCoord,pair_zero,mul_pow,Real.sq_sqrt ha]
      nlinarith [mul_le_mul_of_nonneg_right hx ha]
    have hvs : w 1^2=(z.2:ℝ)^2*B ε (w 0) := by
      dsimp only [w]
      simp only [correctedCoord,pair_zero,pair_one,mul_pow,profileRadius_sq ε hε]
    have hcell : w∈SurfaceCriticalAttachmentTopology.cellDomain 1 ε := by
      change w 1^2≤ε ∧ w 0^2≤ε+w 1^2
      refine ⟨hv,?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (z.2:ℝ))]
    exact ⟨SurfaceCriticalAttachmentTopology.rectInverse ε hε ⟨w,hcell⟩,
      SurfaceCriticalAttachmentTopology.rawCoord_rectInverse ε hε ⟨w,hcell⟩⟩
  · right
    have hlow : 7*ε/4<w 0^2 := by
      by_contra hn
      have hl := le_of_not_gt hn
      have hp : B ε (w 0)=ε := by
        rw [B_eq_add,μ_lower_tail ε hε hl]
        ring
      have hh : w 1^2≤B ε (w 0) := hb.2
      rw [hp] at hh
      exact hv hh
    have hmax : max (w 0^2-ε) ε=ε := max_eq_right (by linarith [hb.1])
    refine ⟨hlow.le,by linarith [hb.1],?_,hb.2⟩
    rw [hmax]
    exact le_of_lt (lt_of_not_ge hv)

/-- Actual global horizontal scale of the corrected raw characteristic cell. -/
def rawScale (ε y : ℝ) : ℝ := Real.sqrt (ε*(1+y^2))
theorem rawScale_pos (ε : ℝ) (hε : 0<ε) (y : ℝ) : 0<rawScale ε y :=
  Real.sqrt_pos.mpr (by positivity)
theorem rawScale_smooth (ε : ℝ) (hε : 0<ε) : ContDiff ℝ ∞ (rawScale ε) := by
  have h : ContDiff ℝ ∞ (fun y:ℝ=>ε*(1+y^2)) := by fun_prop
  exact h.sqrt (by intro y; positivity)
def correctedPreAmbient (ε : ℝ) (p : Plane) : Plane :=
  pairPlaneEquiv (p 0*rawScale ε (p 1),p 1)
def correctedPreInverse (ε : ℝ) (p : Plane) : Plane :=
  pairPlaneEquiv (p 0/rawScale ε (p 1),p 1)
theorem correctedPreAmbient_smooth (ε : ℝ) (hε : 0<ε) :
    ContDiff ℝ ∞ (correctedPreAmbient ε) := by
  have h0 : ContDiff ℝ ∞ (fun p:Plane=>p 0) := (coordinateCovector 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun p:Plane=>p 1) := (coordinateCovector 1).contDiff
  exact pairPlaneEquiv.contDiff.comp ((h0.mul ((rawScale_smooth ε hε).comp h1)).prodMk h1)
theorem correctedPreInverse_smooth (ε : ℝ) (hε : 0<ε) :
    ContDiff ℝ ∞ (correctedPreInverse ε) := by
  have h0 : ContDiff ℝ ∞ (fun p:Plane=>p 0) := (coordinateCovector 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun p:Plane=>p 1) := (coordinateCovector 1).contDiff
  exact pairPlaneEquiv.contDiff.comp ((h0.div ((rawScale_smooth ε hε).comp h1)
    (fun p=>(rawScale_pos ε hε (p 1)).ne')).prodMk h1)
theorem correctedPre_leftInverse (ε : ℝ) (hε : 0<ε) :
    LeftInverse (correctedPreInverse ε) (correctedPreAmbient ε) := by
  intro p
  simp [correctedPreAmbient,correctedPreInverse,(rawScale_pos ε hε (p 1)).ne']
theorem correctedPre_rightInverse (ε : ℝ) (hε : 0<ε) :
    RightInverse (correctedPreInverse ε) (correctedPreAmbient ε) := by
  intro p
  simp [correctedPreAmbient,correctedPreInverse,(rawScale_pos ε hε (p 1)).ne']

def correctedAmbient (ε : ℝ) : Plane→Plane := stripAmbient ε∘correctedPreAmbient ε
def correctedAmbientInverse (ε : ℝ) : Plane→Plane := correctedPreInverse ε∘stripAmbientInverse ε
theorem correctedAmbient_smooth (ε : ℝ) (hε : 0<ε) : ContDiff ℝ ∞ (correctedAmbient ε) :=
  (stripAmbient_smooth ε hε).comp (correctedPreAmbient_smooth ε hε)
theorem correctedAmbientInverse_smooth (ε : ℝ) (hε : 0<ε) :
    ContDiff ℝ ∞ (correctedAmbientInverse ε) :=
  (correctedPreInverse_smooth ε hε).comp (stripAmbientInverse_smooth ε hε)
theorem correctedAmbient_leftInverse (ε : ℝ) (hε : 0<ε) :
    LeftInverse (correctedAmbientInverse ε) (correctedAmbient ε) := by
  intro p
  dsimp only [correctedAmbientInverse,correctedAmbient,Function.comp_apply]
  rw [stripAmbient_leftInverse ε hε,correctedPre_leftInverse ε hε]
theorem correctedAmbient_rightInverse (ε : ℝ) (hε : 0<ε) :
    RightInverse (correctedAmbientInverse ε) (correctedAmbient ε) := by
  intro p
  dsimp only [correctedAmbientInverse,correctedAmbient,Function.comp_apply]
  rw [correctedPre_rightInverse ε hε,stripAmbient_rightInverse ε hε]
def correctedDiffeomorph (ε : ℝ) (hε : 0<ε) :
    Diffeomorph ordinaryModel ordinaryModel Plane Plane ∞ where
  toEquiv := ⟨correctedAmbient ε,correctedAmbientInverse ε,
    correctedAmbient_leftInverse ε hε,correctedAmbient_rightInverse ε hε⟩
  contMDiff_toFun := (correctedAmbient_smooth ε hε).contMDiff
  contMDiff_invFun := (correctedAmbientInverse_smooth ε hε).contMDiff

theorem correctedAmbient_fderiv_injective (ε : ℝ) (hε : 0<ε) (p : Plane) :
    Injective (fderiv ℝ (correctedAmbient ε) p) :=
  derivative_injective_of_leftInverse _ _ (correctedAmbient_smooth ε hε)
    (correctedAmbientInverse_smooth ε hε) (correctedAmbient_leftInverse ε hε) p

theorem correctedPreAmbient_jacobian (ε : ℝ) (hε : 0<ε) (p : Plane) :
    planeJacobian (correctedPreAmbient ε) p=rawScale ε (p 1) := by
  change planeJacobian (horizontalPlaneMap (rawScale ε)) p=rawScale ε (p 1)
  exact horizontalPlaneMap_jacobian (rawScale ε) p _
    ((rawScale_smooth ε hε).differentiable (by simp) _).hasDerivAt

theorem correctedAmbient_jacobian (ε : ℝ) (hε : 0<ε) (p : Plane) :
    planeJacobian (correctedAmbient ε) p=
      rawScale ε (p 1)*profileRadius ε (p 0*rawScale ε (p 1)) := by
  change planeJacobian (stripAmbient ε∘correctedPreAmbient ε) p=_
  rw [planeJacobian_comp _ _ (stripAmbient_smooth ε hε) (correctedPreAmbient_smooth ε hε),
    stripAmbient_jacobian ε hε,correctedPreAmbient_jacobian ε hε]
  simp only [correctedPreAmbient,pair_zero]
  ring

theorem correctedAmbient_jacobian_pos (ε : ℝ) (hε : 0<ε) (p : Plane) :
    0<planeJacobian (correctedAmbient ε) p := by
  rw [correctedAmbient_jacobian ε hε]
  exact mul_pos (rawScale_pos ε hε (p 1)) (profileRadius_pos ε hε _)

def rectCoordinates (z : Rect) : Plane := pairPlaneEquiv ((z.1:ℝ),(z.2:ℝ))
theorem correctedCoord_ambient (ε : ℝ) (z : Rect) :
    correctedCoord ε z=correctedAmbient ε (rectCoordinates z) := by
  simp [correctedCoord,correctedAmbient,correctedPreAmbient,rectCoordinates,stripAmbient,rawScale]

/-- Actual native pair-model diffeomorphism through the public CLM. -/
def pairModelDiffeomorph : Diffeomorph 𝓘(ℝ,ℝ×ℝ) ordinaryModel (ℝ×ℝ) Plane ∞ where
  toEquiv := pairPlaneEquiv.toEquiv
  contMDiff_toFun := pairPlaneEquiv.contDiff.contMDiff
  contMDiff_invFun := pairPlaneEquiv.symm.contDiff.contMDiff

def rectRealCoordinates (z : Rect) : ℝ×ℝ := ((z.1:ℝ),(z.2:ℝ))
/-- Actual native identity between product and normed-product model instances. -/
theorem realProductIdentity_smooth :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (id : (ℝ×ℝ)→(ℝ×ℝ)) :=
  contMDiff_fst.prodMk_space contMDiff_snd
def realProductModelDiffeomorph :
    Diffeomorph (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ,ℝ×ℝ) (ℝ×ℝ) (ℝ×ℝ) ∞ where
  toEquiv := Equiv.refl _
  contMDiff_toFun := realProductIdentity_smooth
  contMDiff_invFun := by
    have h0 : ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ) ∞ (fun p:ℝ×ℝ=>p.1) := contDiff_fst.contMDiff
    have h1 : ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ) ∞ (fun p:ℝ×ℝ=>p.2) := contDiff_snd.contMDiff
    exact h0.prodMk h1

theorem rectRealProduct_isImmersion :
    IsImmersion rectModel (𝓘(ℝ).prod 𝓘(ℝ)) ∞ rectRealCoordinates := by
  have hi : IsImmersion (𝓡∂ 1) 𝓘(ℝ) ∞ (fun z:J=>(z:ℝ)) :=
    (isImmersionOfComplement_subtypeVal_Icc (x:=(-1:ℝ)) (y:=1) (n:=∞)).isImmersion
  exact hi.prodMap hi

theorem rectRealCoordinates_contMDiff :
    ContMDiff rectModel 𝓘(ℝ,ℝ×ℝ) ∞ rectRealCoordinates :=
  realProductIdentity_smooth.comp rectRealProduct_isImmersion.contMDiff

theorem rectRealCoordinates_mfderiv_injective (z : Rect) :
    Injective (mfderiv rectModel 𝓘(ℝ,ℝ×ℝ) rectRealCoordinates z) := by
  change Injective (mfderiv rectModel 𝓘(ℝ,ℝ×ℝ) (id∘rectRealCoordinates) z)
  rw [mfderiv_comp z
    ((realProductIdentity_smooth (rectRealCoordinates z)).mdifferentiableAt (by simp))
    ((rectRealProduct_isImmersion.contMDiff z).mdifferentiableAt (by simp))]
  have hId : Injective (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ,ℝ×ℝ) id (rectRealCoordinates z)) :=
    (realProductModelDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (rectRealCoordinates z)).injective
  exact hId.comp (rectRealProduct_isImmersion.mfderiv_injective (by simp) z)

theorem rectCoordinates_contMDiff : ContMDiff rectModel ordinaryModel ∞ rectCoordinates :=
  pairPlaneEquiv.contDiff.contMDiff.comp rectRealCoordinates_contMDiff

theorem rectCoordinates_mfderiv_injective (z : Rect) :
    Injective (mfderiv rectModel ordinaryModel rectCoordinates z) := by
  change Injective (mfderiv rectModel ordinaryModel (pairPlaneEquiv∘rectRealCoordinates) z)
  have hPairSmooth : ContMDiff 𝓘(ℝ,ℝ×ℝ) ordinaryModel ∞ (pairPlaneEquiv: (ℝ×ℝ)→Plane) :=
    pairPlaneEquiv.contDiff.contMDiff
  rw [mfderiv_comp z
    ((hPairSmooth (rectRealCoordinates z)).mdifferentiableAt (by simp))
    ((rectRealCoordinates_contMDiff z).mdifferentiableAt (by simp))]
  have hPair : Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) ordinaryModel pairPlaneEquiv (rectRealCoordinates z)) :=
    (pairModelDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (rectRealCoordinates z)).injective
  exact hPair.comp (rectRealCoordinates_mfderiv_injective z)

/-- Genuine native rank of the WHOLE corrected corner cell, at every endpoint too. -/
theorem correctedCoord_mfderiv_injective (ε : ℝ) (hε : 0<ε) (z : Rect) :
    Injective (mfderiv rectModel ordinaryModel (correctedCoord ε) z) := by
  have he : correctedCoord ε=correctedAmbient ε∘rectCoordinates :=
    funext (correctedCoord_ambient ε)
  rw [he,mfderiv_comp z
    (((correctedAmbient_smooth ε hε).contMDiff (rectCoordinates z)).mdifferentiableAt (by simp))
    ((rectCoordinates_contMDiff z).mdifferentiableAt (by simp))]
  have hCorrected : Injective (mfderiv ordinaryModel ordinaryModel (correctedAmbient ε) (rectCoordinates z)) :=
    ((correctedDiffeomorph ε hε).mfderivToContinuousLinearEquiv (by simp) (rectCoordinates z)).injective
  exact hCorrected.comp (rectCoordinates_mfderiv_injective z)

/-- True open clock parameter, whose positive width is generated from epsilon. -/
def endOpen (ε : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-endWidth ε) (endWidth ε),isOpen_Ioo⟩
abbrev EndTime (ε : ℝ) := endOpen ε

theorem sigma_squared (i : Fin 2) : σ i^2=1 := by fin_cases i <;> norm_num [σ]
theorem end_time_bounds (ε : ℝ) (hε : 0<ε) (h : EndTime ε) :
    Real.sqrt (9*ε/4)<tau ε+(h:ℝ) ∧ tau ε+(h:ℝ)<2*tau ε := by
  have hl := h.property.1
  have hr := h.property.2
  change -endWidth ε<(h:ℝ) at hl
  change (h:ℝ)<endWidth ε at hr
  have hgap := tailRoot_lt_tau ε hε
  have hτ := tau_pos ε hε
  have hroot := Real.sqrt_nonneg (9*ε/4)
  dsimp only [endWidth] at hl hr
  constructor <;> linarith

/-- The full literal old end-collar coordinate formula. -/
def endCoord (ε : ℝ) (i : Fin 2) (z : EndTime ε×J) : Plane :=
  pairPlaneEquiv (σ i*(tau ε+(z.1:ℝ)),(z.2:ℝ)*Real.sqrt ((tau ε+(z.1:ℝ))^2-ε))

theorem endCoord_tail (ε : ℝ) (hε : 0<ε) (i : Fin 2) (z : EndTime ε×J) :
    9*ε/4<endCoord ε i z 0^2 := by
  have hlow := (end_time_bounds ε hε z.1).1
  have hr := Real.sq_sqrt (by positivity : 0≤9*ε/4)
  have hn := Real.sqrt_nonneg (9*ε/4)
  simp only [endCoord,pair_zero,mul_pow,sigma_squared,one_mul]
  nlinarith

theorem endCoord_profile (ε : ℝ) (hε : 0<ε) (i : Fin 2) (z : EndTime ε×J) :
    endCoord ε i z=stripAmbient ε (pairPlaneEquiv (σ i*(tau ε+(z.1:ℝ)),(z.2:ℝ))) := by
  have ht := endCoord_tail ε hε i z
  have hB : B ε (σ i*(tau ε+(z.1:ℝ)))=(tau ε+(z.1:ℝ))^2-ε := by
    rw [B_eq_add,μ_upper_tail ε hε (by simpa only [endCoord,pair_zero] using ht.le)]
    simp only [mul_pow,sigma_squared,one_mul,add_zero]
  simp [endCoord,stripAmbient,profileRadius,hB]

/-- Whole old-end tube native smoothness includes both closed J endpoints. -/
theorem endCoord_contMDiff (ε : ℝ) (hε : 0<ε) (i : Fin 2) :
    ContMDiff SurfaceNativeBandProduct.bandModel ordinaryModel ∞ (endCoord ε i) := by
  have hh : ContMDiff SurfaceNativeBandProduct.bandModel 𝓘(ℝ) ∞
      (fun z:EndTime ε×J=>(z.1:ℝ)) :=
    (contMDiff_subtype_val (U:=endOpen ε)).comp contMDiff_fst
  have ht : ContMDiff SurfaceNativeBandProduct.bandModel 𝓘(ℝ) ∞
      (fun z:EndTime ε×J=>(z.2:ℝ)) :=
    (contMDiff_subtypeVal_Icc (x:=(-1:ℝ)) (y:=1)).comp contMDiff_snd
  have hu : ContMDiff SurfaceNativeBandProduct.bandModel 𝓘(ℝ) ∞
      (fun z:EndTime ε×J=>σ i*(tau ε+(z.1:ℝ))) :=
    contMDiff_const.mul (contMDiff_const.add hh)
  have hp := pairPlaneEquiv.contDiff.contMDiff.comp (hu.prodMk_space ht)
  have hc := (stripAmbient_smooth ε hε).contMDiff.comp hp
  exact hc.congr (endCoord_profile ε hε i)

theorem endCoord_norm_sq_bound (ε : ℝ) (hε : 0<ε) (i : Fin 2) (z : EndTime ε×J) :
    ‖endCoord ε i z‖^2<19*ε := by
  have ht := end_time_bounds ε hε z.1
  have hτ := tau_pos ε hε
  have hτsq := tau_sq ε hε
  have hroot := Real.sqrt_nonneg (9*ε/4)
  have hrootsq := Real.sq_sqrt (by positivity : 0≤9*ε/4)
  have hs0 : 0<tau ε+(z.1:ℝ) := by linarith
  have hTail : 9*ε/4<(tau ε+(z.1:ℝ))^2 := by nlinarith
  have hSmall : (tau ε+(z.1:ℝ))^2<10*ε := by nlinarith
  have hRad : 0≤(tau ε+(z.1:ℝ))^2-ε := by linarith
  have hY := interval_sq_le_one z.2
  have hMul := mul_le_mul_of_nonneg_right hY hRad
  rw [plane_norm_squared]
  simp only [endCoord,pair_zero,pair_one,mul_pow,sigma_squared,one_mul,Real.sq_sqrt hRad]
  nlinarith

/-- Literal actual band/end raw coordinate clocks; native chart orientation is a separate datum. -/
def bandClockAmbient (ε : ℝ) (p : Plane) : Plane := pairPlaneEquiv (tau ε*p 0,p 1)
def endClockAmbient (ε : ℝ) (i : Fin 2) (p : Plane) : Plane :=
  pairPlaneEquiv (σ i*(tau ε+p 0),p 1)
def bandAmbient (ε : ℝ) : Plane→Plane := stripAmbient ε∘bandClockAmbient ε
def endAmbient (ε : ℝ) (i : Fin 2) : Plane→Plane := stripAmbient ε∘endClockAmbient ε i

theorem bandClockAmbient_smooth (ε : ℝ) : ContDiff ℝ ∞ (bandClockAmbient ε) := by
  have h0 : ContDiff ℝ ∞ (fun p:Plane=>p 0) := (coordinateCovector 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun p:Plane=>p 1) := (coordinateCovector 1).contDiff
  exact pairPlaneEquiv.contDiff.comp (((contDiff_const (c:=tau ε)).mul h0).prodMk h1)
theorem endClockAmbient_smooth (ε : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (endClockAmbient ε i) := by
  have h0 : ContDiff ℝ ∞ (fun p:Plane=>p 0) := (coordinateCovector 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun p:Plane=>p 1) := (coordinateCovector 1).contDiff
  exact pairPlaneEquiv.contDiff.comp
    (((contDiff_const (c:=σ i)).mul ((contDiff_const (c:=tau ε)).add h0)).prodMk h1)

theorem bandClockAmbient_jacobian (ε : ℝ) (p : Plane) :
    planeJacobian (bandClockAmbient ε) p=tau ε := by
  have he : bandClockAmbient ε=triangularPlaneMap (fun s:ℝ=>tau ε*s) (fun _=>(1:ℝ)) := by
    funext w
    simp [bandClockAmbient,triangularPlaneMap]
  rw [he]
  simpa only [mul_one] using triangularPlaneMap_jacobian
    (fun s:ℝ=>tau ε*s) (fun _=>(1:ℝ)) p (tau ε) 0
    (by simpa only [mul_one,id_eq] using (hasDerivAt_id (p 0)).const_mul (tau ε))
    (hasDerivAt_const (p 0) (1:ℝ))

theorem endClockAmbient_jacobian (ε : ℝ) (i : Fin 2) (p : Plane) :
    planeJacobian (endClockAmbient ε i) p=σ i := by
  have he : endClockAmbient ε i=triangularPlaneMap (fun s:ℝ=>σ i*(tau ε+s)) (fun _=>(1:ℝ)) := by
    funext w
    simp [endClockAmbient,triangularPlaneMap]
  rw [he]
  have hf : HasDerivAt (fun s:ℝ=>σ i*(tau ε+s)) (σ i) (p 0) := by
    simpa only [Pi.add_apply,id_eq,zero_add,mul_one] using
      ((hasDerivAt_const (p 0) (tau ε)).add (hasDerivAt_id (p 0))).const_mul (σ i)
  simpa only [mul_one] using triangularPlaneMap_jacobian _ _ p (σ i) 0 hf
    (hasDerivAt_const (p 0) (1:ℝ))

theorem bandAmbient_jacobian (ε : ℝ) (hε : 0<ε) (p : Plane) :
    planeJacobian (bandAmbient ε) p=tau ε*profileRadius ε (tau ε*p 0) := by
  rw [bandAmbient,planeJacobian_comp _ _ (stripAmbient_smooth ε hε) (bandClockAmbient_smooth ε),
    stripAmbient_jacobian ε hε,bandClockAmbient_jacobian]
  simp only [bandClockAmbient,pair_zero]
  ring

theorem endAmbient_jacobian (ε : ℝ) (hε : 0<ε) (i : Fin 2) (p : Plane) :
    planeJacobian (endAmbient ε i) p=σ i*profileRadius ε (σ i*(tau ε+p 0)) := by
  rw [endAmbient,planeJacobian_comp _ _ (stripAmbient_smooth ε hε) (endClockAmbient_smooth ε i),
    stripAmbient_jacobian ε hε,endClockAmbient_jacobian]
  simp only [endClockAmbient,pair_zero]
  ring

section OriginalCarrier
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [surfaceT2 : T2Space S]

omit surfaceT2

/-- SAME smooth scalar constructor; subtraction is pointwise, not a Scalar instance. -/
def roundedScalar (f M : Scalar (S:=S)) : Scalar (S:=S) :=
  ⟨fun q => f q-M q,f.contMDiff.sub M.contMDiff⟩
abbrev Old (f : Scalar (S:=S)) (p : SurfaceInterior S) (ε : ℝ) :=
  Sublevel (f:S→ℝ) (f (p:S)-ε)
abbrev Rounded (f M : Scalar (S:=S)) (p : SurfaceInterior S) (ε : ℝ) :=
  Sublevel ((roundedScalar f M):S→ℝ) (f (p:S)-ε)

/-- Whole closed physical band, with actual original-chart guards proved below. -/
def bandMap (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) (z : Rect) : S :=
  (ψ.symm (bandCoord ε z):S)
def clippedSlab (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) : Set S :=
  imageψ ψ {z | |z 0|<tau ε}
abbrev TrimmedOld (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) :=
  {q : Old f p ε // (q:S)∉clippedSlab ψ ε}
def trimVal (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (q : TrimmedOld f p ψ ε) : S := q.val.val

omit [T2Space S] in
theorem bandCoord_target (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (z : Rect) : bandCoord ε z∈ψ.target := by
  have hε := hSigned.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hSmall := hSigned.2.2.1
  apply hSigned.1.2.2.2.2.2.2.2.2
  rw [Metric.mem_closedBall,dist_zero_right]
  have hb := bandCoord_norm_sq_bound ε hε z
  nlinarith [norm_nonneg (bandCoord ε z)]

theorem bandMap_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    ContMDiff rectModel boundaryModel ∞ (bandMap ψ ε) :=
  hSigned.1.2.2.2.2.2.1.comp_contMDiff (bandCoord_contMDiff ε hSigned.2.1)
    (bandCoord_target f p idx ψ ε r hSigned)

theorem bandMap_injective (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : Injective (bandMap ψ ε) := by
  intro z w h
  have hi : ψ.symm (bandCoord ε z)=ψ.symm (bandCoord ε w) := Subtype.ext h
  have hc := congrArg ψ hi
  rw [ψ.right_inv (bandCoord_target f p idx ψ ε r hSigned z),
    ψ.right_inv (bandCoord_target f p idx ψ ε r hSigned w)] at hc
  exact bandCoord_injective ε hSigned.2.1 hc

theorem bandMap_range (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    range (bandMap ψ ε)=imageψ ψ {z | |z 0|≤tau ε ∧ z 1^2≤B ε (z 0)} := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨bandCoord ε z,⟨bandCoord_target f p idx ψ ε r hSigned z,
      bandCoord_bounds ε hSigned.2.1 z⟩,rfl⟩
  · rintro ⟨z,⟨hz,hp⟩,rfl⟩
    obtain ⟨w,hw⟩ := (Set.ext_iff.mp (bandCoord_range ε hSigned.2.1) z).mpr hp
    exact ⟨w,by simp only [bandMap,hw]⟩

include surfaceT2 in
theorem bandMap_isEmbedding (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : Topology.IsEmbedding (bandMap ψ ε) :=
  ((bandMap_contMDiff f p idx ψ ε r hSigned).continuous.isClosedEmbedding
    (bandMap_injective f p idx ψ ε r hSigned)).isEmbedding

/-- The canonical OLD generated native atlas. -/
@[instance_reducible] def nativeOldChartedSpace (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : ChartedSpace HalfPlane (Old f p ε) :=
  nativeSublevelChartedSpace f hBoundary (f (p:S)-ε)
    (signed_chart_lower_regular f p idx ψ ε r hSigned).1
    (signed_chart_lower_regular f p idx ψ ε r hSigned).2

omit [T2Space S] in
theorem rounded_boundary (f M : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p idx ψ ε r M Φ)
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1) :
    ∀ q:S,boundaryModel.IsBoundaryPoint q → roundedScalar f M q=1 := by
  intro q hq
  have hm : M q=0 := (hMod.2.2.2.2.2.1 q hq).eq_of_nhds
  simp [roundedScalar,hBoundary q hq,hm]

omit [T2Space S] in
theorem rounded_lower_regular (f M : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p idx ψ ε r M Φ) :
    ∀ q:S, roundedScalar f M q=f (p:S)-ε→¬IsCritical (roundedScalar f M) q := by
  intro q hq
  let t : Time := ⟨1,by norm_num [timeOpen]⟩
  have hh : f (p:S)+ε-2*ε*(t:ℝ)=f (p:S)-ε := by dsimp [t]; ring
  have hg : f q-(t:ℝ)*M q=f (p:S)+ε-2*ε*(t:ℝ) := by
    rw [hh]
    simpa [t,roundedScalar] using hq
  have hm := hMod.2.2.2.2.2.2.2.1 t q hg
  simpa [t,roundedScalar] using hm

/-- The canonical rounded generated atlas on the SAME raw sublevel topology. -/
@[instance_reducible] def nativeRoundedChartedSpace (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p idx ψ ε r M Φ) : ChartedSpace HalfPlane (Rounded f M p ε) :=
  nativeSublevelChartedSpace (roundedScalar f M) (rounded_boundary f M p idx ψ ε r Φ hMod hBoundary)
    (f (p:S)-ε) (signed_chart_lower_regular f p idx ψ ε r hSigned).1
    (rounded_lower_regular f M p idx ψ ε r Φ hMod)


/-- Whole actual coordinate tail, not merely an axis equality. -/
theorem profile_tail (ε : ℝ) (hε : 0<ε) (u : ℝ) (hu : 9*ε/4≤u^2) :
    B ε u=u^2-ε := by
  rw [B_eq_add,μ_upper_tail ε hε hu,add_zero]

theorem abs_ge_tau_tail (ε : ℝ) (hε : 0<ε) {u : ℝ} (hu : tau ε≤|u|) :
    9*ε/4≤u^2 := by
  have hτ := tau_sq ε hε
  have hs : tau ε^2≤|u|^2 := (sq_le_sq₀ (tau_pos ε hε).le (abs_nonneg u)).mpr hu
  rw [sq_abs] at hs
  linarith

omit [T2Space S] in
theorem saddle_old_coordinate (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (q : SurfaceInterior S) (hq : q∈ψ.source) :
    f (q:S)≤f (p:S)-ε ↔ ψ q 1^2≤ψ q 0^2-ε := by
  rw [hSigned.1.2.2.2.2.2.2.1 q hq]
  simp only [Q,Fin.val_one,one_ne_zero,ite_false,ite_true]
  constructor <;> intro h <;> linarith

theorem saddle_band_le (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) (z : Rect) :
    f (bandMap ψ ε z)-M (bandMap ψ ε z)≤f (p:S)-ε := by
  have hc := modification_endpoint_coverage f p 1 ψ ε r hSigned M Φ hMod
  have ht := bandCoord_target f p 1 ψ ε r hSigned z
  have h := hc.2.1 (ψ.symm (bandCoord ε z)) (ψ.map_target ht)
  rw [ψ.right_inv ht] at h
  exact h.1.mpr (bandCoord_bounds ε hSigned.2.1 z).2

/-- Whole clipped old plus compact band equality on the original carrier. -/
theorem saddle_whole_carrier (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) :
    {q:S | f q-M q≤f (p:S)-ε}=range (trimVal f p ψ ε)∪range (bandMap ψ ε) := by
  have hε := hSigned.2.1
  have hc := modification_endpoint_coverage f p 1 ψ ε r hSigned M Φ hMod
  ext q
  constructor
  · intro hq
    have hg : q∈cut (fun q:S=>f q-M q) (f (p:S)-ε) := hq
    rw [hc.1] at hg
    rcases hg with hOld | hCoord
    · by_cases hSlab : q∈clippedSlab ψ ε
      · change f q≤f (p:S)-ε at hOld
        obtain ⟨z,⟨hz,hU⟩,heq⟩ := hSlab
        have hi := ψ.map_target hz
        have hO : f (ψ.symm z:S)≤f (p:S)-ε := by simpa [heq] using hOld
        have hV := (saddle_old_coordinate f p ψ ε r hSigned (ψ.symm z) hi).mp hO
        rw [ψ.right_inv hz] at hV
        have hB := (smoothMax_bounds (ε/4) (by positivity) (z 0^2-ε) ε).1
        have hLe : z 1^2≤B ε (z 0) := hV.trans ((le_max_left _ _).trans hB)
        have hZ : z∈range (bandCoord ε) := by rw [bandCoord_range ε hε]; exact ⟨hU.le,hLe⟩
        obtain ⟨w,hw⟩ := hZ
        exact Or.inr ⟨w,by simpa [bandMap,hw] using heq⟩
      · exact Or.inl ⟨⟨⟨q,hOld⟩,hSlab⟩,rfl⟩
    · obtain ⟨z,⟨hz,hV⟩,heq⟩ := hCoord
      change z 1^2≤B ε (z 0) at hV
      by_cases hU : |z 0|≤tau ε
      · obtain ⟨w,hw⟩ := (Set.ext_iff.mp (bandCoord_range ε hε) z).mpr ⟨hU,hV⟩
        exact Or.inr ⟨w,by simpa [bandMap,hw] using heq⟩
      · have hLarge : tau ε≤|z 0| := le_of_lt (lt_of_not_ge hU)
        rw [profile_tail ε hε (z 0) (abs_ge_tau_tail ε hε hLarge)] at hV
        have hO : f (ψ.symm z:S)≤f (p:S)-ε :=
          (saddle_old_coordinate f p ψ ε r hSigned (ψ.symm z) (ψ.map_target hz)).mpr
            (by simpa [ψ.right_inv hz] using hV)
        have hNo : (ψ.symm z:S)∉clippedSlab ψ ε := by
          intro hSlab
          obtain ⟨w,⟨hw,hwu⟩,he⟩ := hSlab
          have hei : ψ.symm w=ψ.symm z := Subtype.ext he
          have hc := congrArg ψ hei
          rw [ψ.right_inv hw,ψ.right_inv hz] at hc
          rw [hc] at hwu
          change |z 0|<tau ε at hwu
          linarith
        exact Or.inl ⟨⟨⟨(ψ.symm z:S),hO⟩,hNo⟩,heq⟩
  · rintro (⟨x,rfl⟩ | ⟨z,rfl⟩)
    · change f x.val.val-M x.val.val≤f (p:S)-ε
      have hO := x.val.property
      have hm := (hMod.2.2.1 (trimVal f p ψ ε x)).1
      dsimp only [trimVal] at hm ⊢
      linarith
    · exact saddle_band_le f p ψ ε r hSigned M Φ hMod z

/-- The compact end faces are actual OLD points, including their endpoints. -/
theorem saddle_face_old (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (y : J) :
    f (bandMap ψ ε (face i,y))≤f (p:S)-ε := by
  have hε := hSigned.2.1
  have ht := bandCoord_target f p 1 ψ ε r hSigned (face i,y)
  apply (saddle_old_coordinate f p ψ ε r hSigned (ψ.symm (bandCoord ε (face i,y))) (ψ.map_target ht)).mpr
  rw [ψ.right_inv ht]
  have hU : (bandCoord ε (face i,y) 0)^2=5*ε/2 := by
    fin_cases i <;> simp [bandCoord,face,σ,tau_sq ε hε]
  have hB : B ε (bandCoord ε (face i,y) 0)=bandCoord ε (face i,y) 0^2-ε :=
    profile_tail ε hε _ (by linarith)
  have hV := (bandCoord_bounds ε hε (face i,y)).2
  exact hV.trans_eq hB


omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem mem_trim_range (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) (q:S) :
    q∈range (trimVal f p ψ ε) ↔ f q≤f (p:S)-ε ∧ q∉clippedSlab ψ ε := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.property,x.property⟩
  · rintro ⟨hOld,hNo⟩
    exact ⟨⟨⟨q,hOld⟩,hNo⟩,rfl⟩

theorem bandMap_clipped_iff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (z : Rect) :
    bandMap ψ ε z∈clippedSlab ψ ε ↔ |(z.1:ℝ)|<1 := by
  have hτ := tau_pos ε hSigned.2.1
  have ht := bandCoord_target f p 1 ψ ε r hSigned z
  constructor
  · rintro ⟨w,⟨hw,hwu⟩,he⟩
    have hi : ψ.symm w=ψ.symm (bandCoord ε z) := Subtype.ext he
    have hc := congrArg ψ hi
    rw [ψ.right_inv hw,ψ.right_inv ht] at hc
    rw [hc] at hwu
    change |bandCoord ε z 0|<tau ε at hwu
    simp only [bandCoord,pair_zero,abs_mul,abs_of_pos hτ] at hwu
    exact (mul_lt_mul_iff_left₀ hτ).mp (by simpa only [mul_one,one_mul,mul_comm] using hwu)
  · intro hx
    refine ⟨bandCoord ε z,⟨ht,?_⟩,rfl⟩
    change |bandCoord ε z 0|<tau ε
    simp only [bandCoord,pair_zero,abs_mul,abs_of_pos hτ]
    simpa using (mul_lt_mul_of_pos_left hx hτ)

/-- BOTH literal closed attaching faces, with no endpoint deleted. -/
theorem saddle_seam_iff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (x y : J) :
    bandMap ψ ε (x,y)∈range (trimVal f p ψ ε) ↔ x=face 0 ∨ x=face 1 := by
  rw [mem_trim_range]
  constructor
  · rintro ⟨_,hNo⟩
    have hNot : ¬|(x:ℝ)|<1 := by
      intro h
      exact hNo ((bandMap_clipped_iff f p ψ ε r hSigned (x,y)).mpr h)
    have hAbs : |(x:ℝ)|=1 := le_antisymm (interval_abs_le_one x) (le_of_not_gt hNot)
    have hs : (x:ℝ)^2=1 := by rw [←sq_abs,hAbs]; norm_num
    have hp : ((x:ℝ)+1)*((x:ℝ)-1)=0 := by nlinarith
    rcases mul_eq_zero.mp hp with hx | hx
    · left
      apply Subtype.ext
      have hv : (x:ℝ)=-1 := by linarith
      simpa [face,σ] using hv
    · right
      apply Subtype.ext
      have hv : (x:ℝ)=1 := by linarith
      simpa [face,σ] using hv
  · rintro (rfl | rfl)
    · refine ⟨saddle_face_old f p ψ ε r hSigned 0 y,?_⟩
      rw [bandMap_clipped_iff f p ψ ε r hSigned (face 0,y)]
      simp [face,σ]
    · refine ⟨saddle_face_old f p ψ ε r hSigned 1 y,?_⟩
      rw [bandMap_clipped_iff f p ψ ε r hSigned (face 1,y)]
      simp [face,σ]


/-- The original-open WHOLE coordinate tail, with no restriction on v. -/
def originalTailPatch (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) : Set S :=
  (Subtype.val : SurfaceInterior S→S) ''
    (ψ.source∩ψ ⁻¹' {z:Plane | 9*ε/4<z 0^2})

omit [T2Space S] in
theorem originalTailPatch_isOpen (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) :
    IsOpen (originalTailPatch ψ ε) := by
  have hc : IsOpen {z:Plane | 9*ε/4<z 0^2} :=
    isOpen_lt continuous_const ((coordinateCovector 0).continuous.pow 2)
  exact interior_inclusion_isOpenEmbedding.isOpenMap _ (ψ.isOpen_inter_preimage hc)

omit [T2Space S] in
theorem originalTailPatch_zero (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) :
    ∀ q∈originalTailPatch ψ ε,M q=0 := by
  rintro q ⟨x,⟨hx,hTail⟩,rfl⟩
  rw [hMod.2.2.2.1 x hx]
  simp only [modelBump,Fin.val_one,ite_true]
  rw [μ_upper_tail ε hSigned.2.1 (le_of_lt hTail),zero_mul]

theorem originalTailPatch_zero_germ (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) {q:S} (hq : q∈originalTailPatch ψ ε) :
    (M:S→ℝ)=ᶠ[𝓝 q] (fun _=>0) := by
  filter_upwards [(originalTailPatch_isOpen ψ ε).mem_nhds hq] with x hx
  exact originalTailPatch_zero f p ψ ε r hSigned M Φ hMod x hx

def endMap (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (i : Fin 2) (z : EndTime ε×J) : S := (ψ.symm (endCoord ε i z):S)

omit [T2Space S] in
theorem endCoord_target (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : EndTime ε×J) :
    endCoord ε i z∈ψ.target := by
  have hε := hSigned.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hSmall := hSigned.2.2.1
  apply hSigned.1.2.2.2.2.2.2.2.2
  rw [Metric.mem_closedBall,dist_zero_right]
  have hn := endCoord_norm_sq_bound ε hε i z
  nlinarith [norm_nonneg (endCoord ε i z)]

theorem endMap_mem_zeroPatch (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : EndTime ε×J) :
    endMap ψ ε i z∈originalTailPatch ψ ε := by
  have ht := endCoord_target f p ψ ε r hSigned i z
  refine ⟨ψ.symm (endCoord ε i z),⟨ψ.map_target ht,?_⟩,rfl⟩
  change 9*ε/4<(ψ (ψ.symm (endCoord ε i z))) 0^2
  rw [ψ.right_inv ht]
  exact endCoord_tail ε hSigned.2.1 i z

theorem endMap_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    ContMDiff SurfaceNativeBandProduct.bandModel boundaryModel ∞ (endMap ψ ε i) :=
  hSigned.1.2.2.2.2.2.1.comp_contMDiff (endCoord_contMDiff ε hSigned.2.1 i)
    (endCoord_target f p ψ ε r hSigned i)

/-- Whole-J source image equality supplies a full original 2D zero germ. -/
theorem endMap_zero_germ (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) (i : Fin 2) (z : EndTime ε×J) :
    (M:S→ℝ)=ᶠ[𝓝 (endMap ψ ε i z)] (fun _=>0) :=
  originalTailPatch_zero_germ f p ψ ε r hSigned M Φ hMod
    (endMap_mem_zeroPatch f p ψ ε r hSigned i z)

/-- Actual original scalar on BOTH complete end collars, including the J endpoints. -/
theorem endMap_scalar (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : EndTime ε×J) :
    f (endMap ψ ε i z) = f (p:S)-ε-
      ((tau ε+(z.1:ℝ))^2-ε)*(1-(z.2:ℝ)^2) := by
  have ht := endCoord_target f p ψ ε r hSigned i z
  have hε := hSigned.2.1
  have hR := end_time_bounds ε hSigned.2.1 z.1
  have hs := Real.sq_sqrt (show 0≤9*ε/4 by positivity)
  have hpos : 0≤(tau ε+(z.1:ℝ))^2-ε := by
    nlinarith [Real.sqrt_nonneg (9*ε/4)]
  dsimp only [endMap]
  rw [hSigned.1.2.2.2.2.2.2.1 (ψ.symm (endCoord ε i z)) (ψ.map_target ht),
    ψ.right_inv ht]
  simp only [Q,Fin.val_one,one_ne_zero,ite_false,ite_true,endCoord,pair_zero,pair_one,
    mul_pow,sigma_squared,one_mul,Real.sq_sqrt hpos]
  ring

def endToOld (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) : EndTime ε×J→Old f p ε := fun z =>
  ⟨endMap ψ ε i z,by
    rw [endMap_scalar f p ψ ε r hSigned i z]
    have hε := hSigned.2.1
    have ht := end_time_bounds ε hSigned.2.1 z.1
    have hs := Real.sq_sqrt (show 0≤9*ε/4 by positivity)
    have hpos : 0≤(tau ε+(z.1:ℝ))^2-ε := by
      nlinarith [Real.sqrt_nonneg (9*ε/4)]
    have hy := interval_sq_le_one z.2
    nlinarith [mul_nonneg hpos (show 0≤1-(z.2:ℝ)^2 by linarith)]⟩

/-- The actual open OLD end tube, with the original signed-chart source guard. -/
def endTubeOpen (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    TopologicalSpace.Opens (Old f p ε) :=
  ⟨(sublevelToInterior f hBoundary (f (p:S)-ε)
      (signed_chart_lower_regular f p 1 ψ ε r hSigned).1) ⁻¹'
      (ψ.source∩ψ ⁻¹' {w:Plane | |σ i*w 0-tau ε|<endWidth ε}),by
    have ho : IsOpen {w:Plane | |σ i*w 0-tau ε|<endWidth ε} :=
      isOpen_lt ((continuous_const.mul (coordinateCovector 0).continuous).sub
        continuous_const).abs continuous_const
    exact (ψ.isOpen_inter_preimage ho).preimage
      (sublevelToInterior_continuous f hBoundary (f (p:S)-ε)
        (signed_chart_lower_regular f p 1 ψ ε r hSigned).1)⟩

theorem endToOld_mem_tube (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : EndTime ε×J) :
    endToOld f p ψ ε r hSigned i z∈endTubeOpen f hBoundary p ψ ε r hSigned i := by
  have ht := endCoord_target f p ψ ε r hSigned i z
  have he : sublevelToInterior f hBoundary (f (p:S)-ε)
      (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
      (endToOld f p ψ ε r hSigned i z)=ψ.symm (endCoord ε i z) := by
    apply Subtype.ext
    rfl
  change _∈ψ.source∩ψ ⁻¹' {w:Plane | |σ i*w 0-tau ε|<endWidth ε}
  rw [he]
  refine ⟨ψ.map_target ht,?_⟩
  change |σ i*(ψ (ψ.symm (endCoord ε i z))) 0-tau ε|<endWidth ε
  rw [ψ.right_inv ht]
  have hσ : σ i*σ i=1 := by nlinarith [sigma_squared i]
  simp only [endCoord,pair_zero]
  rw [←mul_assoc,hσ,one_mul]
  simp only [add_sub_cancel_left]
  apply abs_lt.mpr
  exact ⟨z.1.property.1,z.1.property.2⟩

theorem endToOld_contMDiff (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    letI := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
    ContMDiff SurfaceNativeBandProduct.bandModel boundaryModel ∞
      (endToOld f p ψ ε r hSigned i) := by
  let := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
  apply (native_sublevel_lift_contMDiff_iff_original f hBoundary (f (p:S)-ε)
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).2
    SurfaceNativeBandProduct.bandModel (endToOld f p ψ ε r hSigned i)).mpr
  exact endMap_contMDiff f p ψ ε r hSigned i

abbrev EndTube (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :=
  endTubeOpen f hBoundary p ψ ε r hSigned i

def endTubeCoordinates (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2)
    (q : EndTube f hBoundary p ψ ε r hSigned i) : Plane :=
  ψ (sublevelToInterior f hBoundary (f (p:S)-ε)
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).1 q.val)

omit [T2Space S] in
theorem endTubeCoordinates_tail (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2)
    (q : EndTube f hBoundary p ψ ε r hSigned i) :
    9*ε/4<(endTubeCoordinates f hBoundary p ψ ε r hSigned i q) 0^2 := by
  have hNear : |σ i*(endTubeCoordinates f hBoundary p ψ ε r hSigned i q) 0-tau ε|
      <endWidth ε := q.property.2
  have hε := hSigned.2.1
  have hlow := (abs_lt.mp hNear).1
  have hg := tailRoot_lt_tau ε hSigned.2.1
  have hn := Real.sqrt_nonneg (9*ε/4)
  have hs := Real.sq_sqrt (show 0≤9*ε/4 by positivity)
  have hsign := sigma_squared i
  have hclock : Real.sqrt (9*ε/4)<
      σ i*(endTubeCoordinates f hBoundary p ψ ε r hSigned i q) 0 := by
    dsimp only [endWidth] at hlow
    linarith
  nlinarith [sq_nonneg ((endTubeCoordinates f hBoundary p ψ ε r hSigned i q) 0)]

theorem endTubeCoordinates_vertical (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2)
    (q : EndTube f hBoundary p ψ ε r hSigned i) :
    (endTubeCoordinates f hBoundary p ψ ε r hSigned i q) 1 /
      profileRadius ε ((endTubeCoordinates f hBoundary p ψ ε r hSigned i q) 0)∈Icc (-1:ℝ) 1 := by
  let w := endTubeCoordinates f hBoundary p ψ ε r hSigned i q
  have hf := (saddle_old_coordinate f p ψ ε r hSigned
    (sublevelToInterior f hBoundary (f (p:S)-ε)
      (signed_chart_lower_regular f p 1 ψ ε r hSigned).1 q.val) q.property.1).mp q.val.property
  have hB := profile_tail ε hSigned.2.1 (w 0)
    (endTubeCoordinates_tail f hBoundary p ψ ε r hSigned i q).le
  have hp := profileRadius_pos ε hSigned.2.1 (w 0)
  have hs := profileRadius_sq ε hSigned.2.1 (w 0)
  rw [hB] at hs
  change w 1/profileRadius ε (w 0)∈Icc (-1:ℝ) 1
  constructor
  · apply (le_div_iff₀ hp).mpr
    change w 1^2≤w 0^2-ε at hf
    nlinarith
  · apply (div_le_iff₀ hp).mpr
    change w 1^2≤w 0^2-ε at hf
    nlinarith

def endTubeForward (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    EndTime ε×J→EndTube f hBoundary p ψ ε r hSigned i := fun z =>
  ⟨endToOld f p ψ ε r hSigned i z,endToOld_mem_tube f hBoundary p ψ ε r hSigned i z⟩

def endTubeInverse (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    EndTube f hBoundary p ψ ε r hSigned i→EndTime ε×J := fun q =>
  (⟨σ i*(endTubeCoordinates f hBoundary p ψ ε r hSigned i q) 0-tau ε,
      abs_lt.mp q.property.2⟩,
    ⟨(endTubeCoordinates f hBoundary p ψ ε r hSigned i q) 1/
      profileRadius ε ((endTubeCoordinates f hBoundary p ψ ε r hSigned i q) 0),
      endTubeCoordinates_vertical f hBoundary p ψ ε r hSigned i q⟩)

theorem endTubeCoordinates_forward (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : EndTime ε×J) :
    endTubeCoordinates f hBoundary p ψ ε r hSigned i
      (endTubeForward f hBoundary p ψ ε r hSigned i z)=endCoord ε i z := by
  have he : sublevelToInterior f hBoundary (f (p:S)-ε)
      (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
      (endToOld f p ψ ε r hSigned i z)=ψ.symm (endCoord ε i z) := by
    apply Subtype.ext
    rfl
  change ψ (sublevelToInterior f hBoundary (f (p:S)-ε)
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
    (endToOld f p ψ ε r hSigned i z))=endCoord ε i z
  rw [he,ψ.right_inv (endCoord_target f p ψ ε r hSigned i z)]

theorem endTubeInverse_leftInverse (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    LeftInverse (endTubeInverse f hBoundary p ψ ε r hSigned i)
      (endTubeForward f hBoundary p ψ ε r hSigned i) := by
  intro z
  apply Prod.ext <;> apply Subtype.ext
  · change σ i*(endTubeCoordinates f hBoundary p ψ ε r hSigned i
        (endTubeForward f hBoundary p ψ ε r hSigned i z)) 0-tau ε=(z.1:ℝ)
    rw [endTubeCoordinates_forward]
    have hσ : σ i*σ i=1 := by nlinarith [sigma_squared i]
    simp only [endCoord,pair_zero]
    rw [←mul_assoc,hσ,one_mul,add_sub_cancel_left]
  · change (endTubeCoordinates f hBoundary p ψ ε r hSigned i
        (endTubeForward f hBoundary p ψ ε r hSigned i z)) 1/
      profileRadius ε ((endTubeCoordinates f hBoundary p ψ ε r hSigned i
        (endTubeForward f hBoundary p ψ ε r hSigned i z)) 0)=(z.2:ℝ)
    rw [endTubeCoordinates_forward,endCoord_profile ε hSigned.2.1 i z]
    simp [stripAmbient,(profileRadius_pos ε hSigned.2.1 _).ne']

theorem endTubeInverse_rightInverse (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    RightInverse (endTubeInverse f hBoundary p ψ ε r hSigned i)
      (endTubeForward f hBoundary p ψ ε r hSigned i) := by
  intro q
  let w := endTubeCoordinates f hBoundary p ψ ε r hSigned i q
  have hσ : σ i*σ i=1 := by nlinarith [sigma_squared i]
  have hclock : σ i*(tau ε+(σ i*w 0-tau ε))=w 0 := by
    calc
      _=σ i*σ i*w 0 := by ring
      _=w 0 := by rw [hσ,one_mul]
  have hc : endCoord ε i (endTubeInverse f hBoundary p ψ ε r hSigned i q)=w := by
    rw [endCoord_profile ε hSigned.2.1 i]
    change stripAmbient ε (pairPlaneEquiv
      (σ i*(tau ε+(σ i*w 0-tau ε)),w 1/profileRadius ε (w 0)))=w
    rw [hclock]
    simp [stripAmbient,(profileRadius_pos ε hSigned.2.1 (w 0)).ne']
  apply Subtype.ext
  apply Subtype.ext
  change (ψ.symm (endCoord ε i (endTubeInverse f hBoundary p ψ ε r hSigned i q)):S)=q.val.val
  rw [hc]
  exact congrArg Subtype.val (ψ.left_inv q.property.1)

omit [T2Space S] in
theorem endTubeCoordinates_contMDiff (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    letI := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
    ContMDiff boundaryModel ordinaryModel ∞ (endTubeCoordinates f hBoundary p ψ ε r hSigned i) := by
  let := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
  have hj := native_sublevel_inclusion_contMDiff f hBoundary (f (p:S)-ε)
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).2
  exact hSigned.1.2.2.2.1.comp_contMDiff (hj.comp contMDiff_subtype_val)
    (fun q => q.property.1)

theorem endTubeForward_contMDiff (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    letI := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
    ContMDiff SurfaceNativeBandProduct.bandModel boundaryModel ∞
      (endTubeForward f hBoundary p ψ ε r hSigned i) := by
  let := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
  exact (ContMDiff.subtypeVal_comp_iff (endTubeOpen f hBoundary p ψ ε r hSigned i)
    (endTubeForward f hBoundary p ψ ε r hSigned i)).mp
    (endToOld_contMDiff f hBoundary p ψ ε r hSigned i)

theorem endTubeInverse_contMDiff (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    letI := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
    ContMDiff boundaryModel SurfaceNativeBandProduct.bandModel ∞
      (endTubeInverse f hBoundary p ψ ε r hSigned i) := by
  let := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
  let k := endTubeCoordinates f hBoundary p ψ ε r hSigned i
  have hk := endTubeCoordinates_contMDiff f hBoundary p ψ ε r hSigned i
  have h0 : ContMDiff boundaryModel 𝓘(ℝ) ∞ (fun q => k q 0) :=
    (coordinateCovector 0).contDiff.contMDiff.comp hk
  have h1 : ContMDiff boundaryModel 𝓘(ℝ) ∞ (fun q => k q 1) :=
    (coordinateCovector 1).contDiff.contMDiff.comp hk
  have hh : ContMDiff boundaryModel 𝓘(ℝ) ∞ (fun q => σ i*k q 0-tau ε) :=
    (contMDiff_const.mul h0).sub contMDiff_const
  have ht : ContMDiff boundaryModel 𝓘(ℝ) ∞
      (fun q => k q 1/profileRadius ε (k q 0)) :=
    by
      have hs := (coordinateCovector 1).contDiff.contMDiff.comp
        ((stripAmbientInverse_smooth ε hSigned.2.1).contMDiff.comp hk)
      change ContMDiff boundaryModel 𝓘(ℝ) ∞
        (fun q => (stripAmbientInverse ε (k q)) 1) at hs
      simpa only [stripAmbientInverse,pair_one] using hs
  have hf : ContMDiff boundaryModel 𝓘(ℝ) ∞
      (fun q => (endTubeInverse f hBoundary p ψ ε r hSigned i q).1) := by
    apply (ContMDiff.subtypeVal_comp_iff (endOpen ε) _).mp
    exact hh
  have hs : ContMDiff boundaryModel (𝓡∂ 1) ∞
      (fun q => (endTubeInverse f hBoundary p ψ ε r hSigned i q).2) := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    refine ⟨Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr ht.continuous,?_⟩
    exact ht
  exact hf.prodMk hs

/-- Genuine two-way native collar on the whole closed J, with actual open time padding. -/
def endTubeDiffeomorph (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    letI := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
    Diffeomorph SurfaceNativeBandProduct.bandModel boundaryModel
      (EndTime ε×J) (EndTube f hBoundary p ψ ε r hSigned i) ∞ := by
  letI := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
  exact {
    toEquiv := ⟨endTubeForward f hBoundary p ψ ε r hSigned i,
      endTubeInverse f hBoundary p ψ ε r hSigned i,
      endTubeInverse_leftInverse f hBoundary p ψ ε r hSigned i,
      endTubeInverse_rightInverse f hBoundary p ψ ε r hSigned i⟩
    contMDiff_toFun := endTubeForward_contMDiff f hBoundary p ψ ε r hSigned i
    contMDiff_invFun := endTubeInverse_contMDiff f hBoundary p ψ ε r hSigned i }

def endDefault (ε : ℝ) (hε : 0<ε) : EndTime ε×J :=
  (⟨0,by have hw:=endWidth_pos ε hε; change -endWidth ε<0 ∧ 0<endWidth ε; constructor <;> linarith⟩,
    ⟨0,by norm_num⟩)

def endInverseTotal (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2)
    (q : Old f p ε) : EndTime ε×J := by
  classical
  exact if hq : q∈endTubeOpen f hBoundary p ψ ε r hSigned i then
    endTubeInverse f hBoundary p ψ ε r hSigned i ⟨q,hq⟩
  else endDefault ε hSigned.2.1

/-- Actual native end partial diffeomorphism; inverse smoothness is only on its true open target. -/
def endPartialDiffeomorph (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    letI := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
    PartialDiffeomorph SurfaceNativeBandProduct.bandModel boundaryModel
      (EndTime ε×J) (Old f p ε) ∞ := by
  letI := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
  exact {
    toFun := endToOld f p ψ ε r hSigned i
    invFun := endInverseTotal f hBoundary p ψ ε r hSigned i
    source := univ
    target := endTubeOpen f hBoundary p ψ ε r hSigned i
    map_source' := fun z _ => endToOld_mem_tube f hBoundary p ψ ε r hSigned i z
    map_target' := fun _ _ => mem_univ _
    left_inv' := by
      intro z _
      dsimp only [endInverseTotal]
      rw [dite_eq_left (endToOld_mem_tube f hBoundary p ψ ε r hSigned i z)]
      exact endTubeInverse_leftInverse f hBoundary p ψ ε r hSigned i z
    right_inv' := by
      intro q hq
      dsimp only [endInverseTotal]
      split_ifs with hm
      · exact congrArg Subtype.val (endTubeInverse_rightInverse f hBoundary p ψ ε r hSigned i ⟨q,hm⟩)
      · exact (hm hq).elim
    open_source := isOpen_univ
    open_target := (endTubeOpen f hBoundary p ψ ε r hSigned i).isOpen
    contMDiffOn_toFun := (endToOld_contMDiff f hBoundary p ψ ε r hSigned i).contMDiffOn
    contMDiffOn_invFun := by
      intro q hq
      have hh : ContMDiff boundaryModel SurfaceNativeBandProduct.bandModel ∞
          (fun z : EndTube f hBoundary p ψ ε r hSigned i =>
            endInverseTotal f hBoundary p ψ ε r hSigned i z.val) :=
        (endTubeInverse_contMDiff f hBoundary p ψ ε r hSigned i).congr
          (fun z => by simp only [endInverseTotal,dite_eq_left z.property])
      exact (contMDiffAt_subtype_iff.mp (hh ⟨q,hq⟩)).contMDiffWithinAt }

/-- Actual signed ordinary chart and inverse, built from the frozen factory's smoothness proofs. -/
def signedChartPartialDiffeomorph (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) :
    PartialDiffeomorph ordinaryModel ordinaryModel (SurfaceInterior S) Plane ∞ where
  toPartialEquiv := ψ.toPartialEquiv
  open_source := ψ.open_source
  open_target := ψ.open_target
  contMDiffOn_toFun := hCore.2.2.2.1
  contMDiffOn_invFun := hCore.2.2.2.2.1

omit [T2Space S] in
theorem signedChart_inverse_mfderiv_injective (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (w : Plane) (hw : w∈ψ.target) :
    Injective (mfderiv ordinaryModel ordinaryModel ψ.symm w) := by
  let e := signedChartPartialDiffeomorph f p idx ψ r hCore
  have he : IsLocalDiffeomorphAt ordinaryModel ordinaryModel ∞ ψ.symm w :=
    ⟨e.symm,hw,by intro x hx; rfl⟩
  exact (he.mfderivToContinuousLinearEquiv (by simp)).injective

omit [T2Space S] in
theorem correctedCoord_target (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (z : Rect) : correctedCoord ε z∈ψ.target := by
  apply hSigned.1.2.2.2.2.2.2.2.2
  rw [Metric.mem_closedBall,dist_zero_right]
  have hn := correctedCoord_norm_sq_bound ε hSigned.2.1 z
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hsmall := hSigned.2.2.1
  nlinarith [norm_nonneg (correctedCoord ε z)]

def correctedMap (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (z : Rect) : S := (ψ.symm (correctedCoord ε z):S)

def correctedMapInterior (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (z : Rect) : SurfaceInterior S := ψ.symm (correctedCoord ε z)

theorem correctedMap_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    ContMDiff rectModel boundaryModel ∞ (correctedMap ψ ε) :=
  hSigned.1.2.2.2.2.2.1.comp_contMDiff (correctedCoord_contMDiff ε hSigned.2.1)
    (correctedCoord_target f p ψ ε r hSigned)

theorem correctedMapInterior_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    ContMDiff rectModel ordinaryModel ∞ (correctedMapInterior ψ ε) :=
  hSigned.1.2.2.2.2.1.comp_contMDiff (correctedCoord_contMDiff ε hSigned.2.1)
    (correctedCoord_target f p ψ ε r hSigned)

theorem correctedMapInterior_mfderiv_injective (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (z : Rect) :
    Injective (mfderiv rectModel ordinaryModel (correctedMapInterior ψ ε) z) := by
  have ht := correctedCoord_target f p ψ ε r hSigned z
  have hψ := (hSigned.1.2.2.2.2.1 _ ht).contMDiffAt (ψ.open_target.mem_nhds ht)
  have he : mfderiv rectModel ordinaryModel (correctedMapInterior ψ ε) z =
      (mfderiv ordinaryModel ordinaryModel ψ.symm (correctedCoord ε z)).comp
        (mfderiv rectModel ordinaryModel (correctedCoord ε) z) :=
    mfderiv_comp z (hψ.mdifferentiableAt (by simp))
      ((correctedCoord_contMDiff ε hSigned.2.1 z).mdifferentiableAt (by simp))
  rw [he]
  exact (signedChart_inverse_mfderiv_injective f p 1 ψ r hSigned.1 _ ht).comp
    (correctedCoord_mfderiv_injective ε hSigned.2.1 z)

theorem correctedMap_injective (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) : Injective (correctedMap ψ ε) := by
  intro z w he
  have hi : ψ.symm (correctedCoord ε z)=ψ.symm (correctedCoord ε w) := Subtype.ext he
  have hc := congrArg ψ hi
  rw [ψ.right_inv (correctedCoord_target f p ψ ε r hSigned z),
    ψ.right_inv (correctedCoord_target f p ψ ε r hSigned w)] at hc
  have ha : Injective (correctedAmbient ε) := (correctedDiffeomorph ε hSigned.2.1).injective
  rw [correctedCoord_ambient,correctedCoord_ambient] at hc
  have hxy := ha hc
  apply Prod.ext <;> apply Subtype.ext
  · simpa only [rectCoordinates,pair_zero] using congrArg (fun q:Plane=>q 0) hxy
  · simpa only [rectCoordinates,pair_one] using congrArg (fun q:Plane=>q 1) hxy

include surfaceT2 in
theorem correctedMap_isEmbedding (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) : Topology.IsEmbedding (correctedMap ψ ε) :=
  ((correctedMap_contMDiff f p ψ ε r hSigned).continuous.isClosedEmbedding
    (correctedMap_injective f p ψ ε r hSigned)).isEmbedding

theorem correctedMap_endpoint_containment (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (z : Rect) :
    correctedMap ψ ε z∈imageψ ψ (endpointCellCoordinates 1 ε) :=
  ⟨correctedCoord ε z,⟨correctedCoord_target f p ψ ε r hSigned z,
    correctedCoord_mem_endpointCell ε hSigned.2.1 z⟩,rfl⟩

/-- The corrected whole characteristic cell belongs to the SAME actual rounded sublevel. -/
theorem correctedMap_le (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) (z : Rect) :
    f (correctedMap ψ ε z)-M (correctedMap ψ ε z)≤f (p:S)-ε := by
  have hcov := modification_endpoint_coverage f p 1 ψ ε r hSigned M Φ hMod
  have ht := correctedCoord_target f p ψ ε r hSigned z
  have hh := hcov.2.1 (ψ.symm (correctedCoord ε z)) (ψ.map_target ht)
  rw [ψ.right_inv ht] at hh
  exact hh.1.mpr (correctedCoord_bounds ε hSigned.2.1 z).2

def correctedToRounded (f M : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) : Rect→Rounded f M p ε := fun z =>
  ⟨correctedMap ψ ε z,correctedMap_le f p ψ ε r hSigned M Φ hMod z⟩

theorem correctedToRounded_contMDiff (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hBoundary p 1 ψ ε r hSigned M Φ hMod
    ContMDiff rectModel boundaryModel ∞ (correctedToRounded f M p ψ ε r hSigned Φ hMod) := by
  let := nativeRoundedChartedSpace f hBoundary p 1 ψ ε r hSigned M Φ hMod
  apply (native_sublevel_lift_contMDiff_iff_original (roundedScalar f M)
    (rounded_boundary f M p 1 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
    (rounded_lower_regular f M p 1 ψ ε r Φ hMod) rectModel
    (correctedToRounded f M p ψ ε r hSigned Φ hMod)).mpr
  exact correctedMap_contMDiff f p ψ ε r hSigned

omit [T2Space S] in
theorem cap_chart_strict (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) (q : SurfaceInterior S) (hq : q∈ψ.source) :
    f (q:S)-M (q:S)<f (p:S)-ε := by
  have hε := hSigned.2.1
  have hf := hSigned.1.2.2.2.2.2.2.1 q hq
  have hm := hMod.2.2.2.1 q hq
  have hn : Q 2 (ψ q)= -(‖ψ q‖^2) := by
    rw [plane_norm_squared]
    simp [Q]
    ring
  rw [hn] at hf
  have hnonneg := (hMod.2.2.1 (q:S)).1
  by_contra hbad
  have hNorm : ‖ψ q‖^2≤ε := by linarith
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hcut : ‖ψ q‖^2/r^2≤1 := (div_le_one (sq_pos_of_pos hr)).mpr (by linarith [hSigned.2.2.1,hε])
  rw [hm] at hnonneg
  have hvalue : M (q:S)=3*ε := by
    rw [hm]
    simp only [modelBump,Fin.val_two,show (2:ℕ)≠1 by norm_num,ite_false,χ_one hcut,mul_one]
  linarith [hvalue,hSigned.2.1,sq_nonneg ‖ψ q‖]

/-- Literal raw/max rounding restricted to the corrected characteristic cell is the smooth formula. -/
theorem correctedCoord_eq_hraw_raw (ε : ℝ) (hε : 0<ε) (z : Rect) :
    correctedCoord ε z=SurfaceCriticalAttachmentTopology.hraw ε (rawCoord ε z) := by
  let u := (z.1:ℝ)*Real.sqrt (ε*(1+(z.2:ℝ)^2))
  have ha : 0≤ε*(1+(z.2:ℝ)^2) := by positivity
  have hu : u^2≤2*ε := by
    dsimp only [u]
    rw [mul_pow,Real.sq_sqrt ha]
    nlinarith [interval_sq_le_one z.2,
      mul_le_mul_of_nonneg_right (interval_sq_le_one z.1) ha]
  have hR : SurfaceCriticalAttachmentTopology.R ε u=ε := by
    exact max_eq_right (by linarith)
  have harg : ε+ε*(z.2:ℝ)^2=ε*(1+(z.2:ℝ)^2) := by ring
  have hεroot : Real.sqrt ε≠0 := (Real.sqrt_pos.mpr hε).ne'
  simp only [SurfaceCriticalAttachmentTopology.hraw,rawCoord,pair_zero,pair_one,harg]
  change pairPlaneEquiv (u,(z.2:ℝ)*profileRadius ε u)=
    pairPlaneEquiv (u,Real.sqrt ε*(z.2:ℝ)*Real.sqrt (B ε u/SurfaceCriticalAttachmentTopology.R ε u))
  rw [hR,Real.sqrt_div ((B_bounds ε hε u).1.trans' hε.le)]
  congr 1
  apply Prod.ext
  · rfl
  · dsimp only [profileRadius]
    field_simp [hεroot]

theorem correctedToRounded_mfderiv_injective (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) (z : Rect) :
    letI := nativeRoundedChartedSpace f hBoundary p 1 ψ ε r hSigned M Φ hMod
    Injective (mfderiv rectModel boundaryModel
      (correctedToRounded f M p ψ ε r hSigned Φ hMod) z) := by
  let := nativeRoundedChartedSpace f hBoundary p 1 ψ ε r hSigned M Φ hMod
  let j := sublevelToInterior (roundedScalar f M)
    (rounded_boundary f M p 1 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
  let k := correctedToRounded f M p ψ ε r hSigned Φ hMod
  have hj : ContMDiff boundaryModel ordinaryModel ∞ j :=
    native_sublevel_inclusion_contMDiff (roundedScalar f M)
      (rounded_boundary f M p 1 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
      (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
      (rounded_lower_regular f M p 1 ψ ε r Φ hMod)
  have hk := correctedToRounded_contMDiff f M hBoundary p ψ ε r hSigned Φ hMod
  have he : j∘k=correctedMapInterior ψ ε := by
    funext x
    apply Subtype.ext
    rfl
  have hi : Injective (mfderiv rectModel ordinaryModel (j∘k) z) := by
    rw [he]
    exact correctedMapInterior_mfderiv_injective f p ψ ε r hSigned z
  have hd := mfderiv_comp z ((hj (k z)).mdifferentiableAt (by simp))
    ((hk z).mdifferentiableAt (by simp))
  rw [hd] at hi
  intro v w hvw
  apply hi
  exact congrArg (mfderiv boundaryModel ordinaryModel j (k z)) hvw

/-- Smooth inverse coordinates on the actual signed-chart source only. -/
def correctedInverseCoordinates (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε : ℝ) (q : SurfaceInterior S) : Plane := correctedAmbientInverse ε (ψ q)

omit [T2Space S] in
theorem correctedInverseCoordinates_contMDiffOn (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    ContMDiffOn ordinaryModel ordinaryModel ∞ (correctedInverseCoordinates ψ ε) ψ.source :=
  (correctedAmbientInverse_smooth ε hSigned.2.1).contMDiff.comp_contMDiffOn
    hSigned.1.2.2.2.1

theorem correctedInverseCoordinates_cell (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (z : Rect) :
    correctedInverseCoordinates ψ ε (correctedMapInterior ψ ε z)=rectCoordinates z := by
  change correctedAmbientInverse ε (ψ (ψ.symm (correctedCoord ε z)))=rectCoordinates z
  rw [ψ.right_inv (correctedCoord_target f p ψ ε r hSigned z),correctedCoord_ambient]
  exact correctedAmbient_leftInverse ε hSigned.2.1 (rectCoordinates z)

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem correctedInverseCoordinates_formula (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε : ℝ) (q : SurfaceInterior S) :
    correctedInverseCoordinates ψ ε q=pairPlaneEquiv
      ((ψ q) 0/Real.sqrt (ε*(1+((ψ q) 1/profileRadius ε ((ψ q) 0))^2)),
       (ψ q) 1/profileRadius ε ((ψ q) 0)) := by
  simp [correctedInverseCoordinates,correctedAmbientInverse,correctedPreInverse,
    stripAmbientInverse,rawScale]

section NativeDiskPieces
attribute [local instance] StandardDiskManifold.diskChartedSpace
  StandardDiskManifold.disk_isManifold StandardDiskManifold.diskCompactSpace

/-- Actual ambient positive radial scaling, with its literal smooth inverse. -/
def scaleDiffeomorph (R : ℝ) (hR : 0<R) :
    Diffeomorph ordinaryModel ordinaryModel Plane Plane ∞ where
  toEquiv := ⟨(fun p => R • p),(fun p => R⁻¹ • p),
    (by intro p; change R⁻¹ • (R • p)=p; rw [smul_smul,inv_mul_cancel₀ hR.ne',one_smul]),
    (by intro p; change R • (R⁻¹ • p)=p; rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul])⟩
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun p:Plane=>R • p) from by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun p:Plane=>(R⁻¹:ℝ) • p) from by fun_prop).contMDiff

def scaledDiskCoord (R : ℝ) (d : StandardDiskManifold.Disk) : Plane := R • (d:Plane)

theorem scaledDiskCoord_contMDiff (R : ℝ) :
    ContMDiff boundaryModel ordinaryModel ∞ (scaledDiskCoord R) := by
  change ContMDiff boundaryModel ordinaryModel ∞
    (fun d => R • StandardDiskAmbientSmooth.inclusion d)
  have hR : ContMDiff boundaryModel 𝓘(ℝ) ∞
      (fun _ : StandardDiskManifold.Disk => R) := contMDiff_const
  exact hR.smul StandardDiskAmbientSmooth.inclusion_contMDiff

theorem scaledDiskCoord_mfderiv_injective (R : ℝ) (hR : 0<R) (d : StandardDiskManifold.Disk) :
    Injective (mfderiv boundaryModel ordinaryModel (scaledDiskCoord R) d) := by
  have hinc : ContMDiff boundaryModel ordinaryModel ∞ StandardDiskAmbientSmooth.inclusion :=
    StandardDiskAmbientSmooth.inclusion_contMDiff
  have hsc := (scaleDiffeomorph R hR).contMDiff
  have he : mfderiv boundaryModel ordinaryModel (scaledDiskCoord R) d=
      (mfderiv ordinaryModel ordinaryModel (scaleDiffeomorph R hR) (d:Plane)).comp
        (mfderiv boundaryModel ordinaryModel StandardDiskAmbientSmooth.inclusion d) := by
    have heq : (scaleDiffeomorph R hR:Plane→Plane)∘StandardDiskAmbientSmooth.inclusion=
        scaledDiskCoord R := rfl
    rw [←heq]
    exact mfderiv_comp d ((hsc (d:Plane)).mdifferentiableAt (by simp))
      ((hinc d).mdifferentiableAt (by simp))
  rw [he]
  exact ((scaleDiffeomorph R hR).mfderivToContinuousLinearEquiv (by simp) (d:Plane)).injective.comp
    (StandardDiskAmbientSmooth.inclusion_mfderiv_injective d)

omit [T2Space S] in
theorem scaledDiskCoord_target (f : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r)
    (d : StandardDiskManifold.Disk) : scaledDiskCoord R d∈ψ.target := by
  apply hCore.2.2.2.2.2.2.2.2
  rw [Metric.mem_closedBall,dist_zero_right]
  dsimp only [scaledDiskCoord]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  have hd := StandardDiskManifold.disk_norm_le_one d
  have hr := hCore.2.2.2.2.2.2.2.1
  nlinarith

def diskMapInterior (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (R : ℝ)
    (d : StandardDiskManifold.Disk) : SurfaceInterior S := ψ.symm (scaledDiskCoord R d)

theorem diskMapInterior_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r) :
    ContMDiff boundaryModel ordinaryModel ∞ (diskMapInterior ψ R) :=
  hCore.2.2.2.2.1.comp_contMDiff (scaledDiskCoord_contMDiff R)
    (scaledDiskCoord_target f p idx ψ r R hCore hR hRr)

theorem diskMapInterior_mfderiv_injective (f : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r)
    (d : StandardDiskManifold.Disk) :
    Injective (mfderiv boundaryModel ordinaryModel (diskMapInterior ψ R) d) := by
  have ht := scaledDiskCoord_target f p idx ψ r R hCore hR hRr d
  have hψ := (hCore.2.2.2.2.1 _ ht).contMDiffAt (ψ.open_target.mem_nhds ht)
  have he : mfderiv boundaryModel ordinaryModel (diskMapInterior ψ R) d=
      (mfderiv ordinaryModel ordinaryModel ψ.symm (scaledDiskCoord R d)).comp
        (mfderiv boundaryModel ordinaryModel (scaledDiskCoord R) d) :=
    mfderiv_comp d (hψ.mdifferentiableAt (by simp))
      ((scaledDiskCoord_contMDiff R d).mdifferentiableAt (by simp))
  rw [he]
  exact (signedChart_inverse_mfderiv_injective f p idx ψ r hCore _ ht).comp
    (scaledDiskCoord_mfderiv_injective R hR d)

omit [T2Space S] in
/-- Both actual birth/cap disk radii are generated strictly within the SAME signed chart. -/
theorem signed_disk_radii (f : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    0<Real.sqrt (2*ε) ∧ Real.sqrt (2*ε)<r ∧ 0<Real.sqrt ε ∧ Real.sqrt ε<r := by
  have hε := hSigned.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hsmall := hSigned.2.2.1
  have hs := Real.sq_sqrt (show 0≤2*ε by positivity)
  have ht := Real.sq_sqrt hε.le
  refine ⟨Real.sqrt_pos.mpr (by positivity),?_,Real.sqrt_pos.mpr hε,?_⟩ <;>
    nlinarith [Real.sqrt_nonneg (2*ε),Real.sqrt_nonneg ε]

/-- The literal actual bump equals its generated plateau on the WHOLE radial disk. -/
theorem radial_model_bump (idx : Fin 3) (hidx : idx.val≠1)
    (ε r R : ℝ) (_hε : 0<ε) (hr : 0<r) (hR : 0<R) (hRr : R≤r)
    (d : StandardDiskManifold.Disk) : modelBump idx ε r (scaledDiskCoord R d)=3*ε := by
  have hn : ‖scaledDiskCoord R d‖≤r := by
    dsimp only [scaledDiskCoord]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    have hd := StandardDiskManifold.disk_norm_le_one d
    nlinarith
  have hsq : ‖scaledDiskCoord R d‖^2≤r^2 :=
    (sq_le_sq₀ (norm_nonneg _) hr.le).mpr hn
  have hcut : ‖scaledDiskCoord R d‖^2/r^2≤1 := (div_le_one (sq_pos_of_pos hr)).mpr hsq
  simp only [modelBump,hidx,ite_false,χ_one hcut,mul_one]

theorem radial_disk_modification (f : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r R : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p idx ψ ε r M Φ) (hidx : idx.val≠1)
    (hR : 0<R) (hRr : R≤r) (d : StandardDiskManifold.Disk) : M (diskMap ψ R d)=3*ε := by
  have ht := scaledDiskCoord_target f p idx ψ r R hSigned.1 hR hRr d
  change M (ψ.symm (scaledDiskCoord R d):S)=3*ε
  rw [hMod.2.2.2.1 _ (ψ.map_target ht),ψ.right_inv ht]
  exact radial_model_bump idx hidx ε r R hSigned.2.1 hSigned.1.2.2.2.2.2.2.2.1 hR hRr d

theorem birth_disk_rounded_value (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) (d : StandardDiskManifold.Disk) :
    f (diskMap ψ (Real.sqrt (2*ε)) d)-M (diskMap ψ (Real.sqrt (2*ε)) d)=
      f (p:S)-3*ε+2*ε*‖(d:Plane)‖^2 := by
  have hrad := signed_disk_radii f p 0 ψ ε r hSigned
  have hf := scaled_disk_chart_value f p 0 ψ r hSigned.1 hrad.1 hrad.2.1.le d
  have hm := radial_disk_modification f p 0 ψ ε r (Real.sqrt (2*ε)) hSigned M Φ hMod
    (by norm_num) hrad.1 hrad.2.1.le d
  have hQ : Q 0 (Real.sqrt (2*ε) • (d:Plane))=‖Real.sqrt (2*ε) • (d:Plane)‖^2 := by
    rw [plane_norm_squared]
    simp only [Q,Fin.val_zero,ite_true]
  rw [hf,hm,hQ,norm_smul,Real.norm_eq_abs,abs_of_pos hrad.1,mul_pow,
    Real.sq_sqrt (show 0≤2*ε from by have hε:=hSigned.2.1; positivity)]
  ring

-- Actual birth normal in ordered(s,theta), not an orientation certificate.
def birthNormalValue (ε : ℝ) (s : ℝ) : ℝ := -2*ε*(2*s-s^2)
theorem birthNormalValue_hasDerivAt (ε s : ℝ) :
    HasDerivAt (birthNormalValue ε) (-4*ε+4*ε*s) s := by
  convert ((hasDerivAt_const s (-2*ε)).mul
    (((hasDerivAt_id s).const_mul 2).sub ((hasDerivAt_id s).pow 2))) using 1 <;>
    try funext x
  all_goals simp only [birthNormalValue,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,id_eq] <;> ring

def birthDiskToRounded (f M : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) : StandardDiskManifold.Disk→Rounded f M p ε := fun d =>
  ⟨diskMap ψ (Real.sqrt (2*ε)) d,by
    change f (diskMap ψ (Real.sqrt (2*ε)) d)-M (diskMap ψ (Real.sqrt (2*ε)) d)≤f (p:S)-ε
    rw [birth_disk_rounded_value f p ψ ε r hSigned M Φ hMod d]
    have hd := StandardDiskManifold.disk_norm_le_one d
    have hε := hSigned.2.1
    have hs : ‖(d:Plane)‖^2≤1 := by nlinarith [norm_nonneg (d:Plane)]
    have hm := mul_le_mul_of_nonneg_left hs (show 0≤2*ε by positivity)
    nlinarith⟩

def capDiskToRounded (f M : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) : StandardDiskManifold.Disk→Rounded f M p ε := fun d =>
  ⟨diskMap ψ (Real.sqrt ε) d,by
    have hrad := signed_disk_radii f p 2 ψ ε r hSigned
    have ht := scaledDiskCoord_target f p 2 ψ r (Real.sqrt ε) hSigned.1 hrad.2.2.1 hrad.2.2.2.le d
    exact (cap_chart_strict f p ψ ε r hSigned M Φ hMod
      (ψ.symm (scaledDiskCoord (Real.sqrt ε) d)) (ψ.map_target ht)).le⟩

theorem birthDiskToRounded_contMDiff (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hBoundary p 0 ψ ε r hSigned M Φ hMod
    ContMDiff boundaryModel boundaryModel ∞ (birthDiskToRounded f M p ψ ε r hSigned Φ hMod) := by
  let := nativeRoundedChartedSpace f hBoundary p 0 ψ ε r hSigned M Φ hMod
  have hrad := signed_disk_radii f p 0 ψ ε r hSigned
  apply (native_sublevel_lift_contMDiff_iff_original (roundedScalar f M)
    (rounded_boundary f M p 0 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
    (signed_chart_lower_regular f p 0 ψ ε r hSigned).1
    (rounded_lower_regular f M p 0 ψ ε r Φ hMod) boundaryModel
    (birthDiskToRounded f M p ψ ε r hSigned Φ hMod)).mpr
  exact hSigned.1.2.2.2.2.2.1.comp_contMDiff (scaledDiskCoord_contMDiff (Real.sqrt (2*ε)))
    (scaledDiskCoord_target f p 0 ψ r (Real.sqrt (2*ε)) hSigned.1 hrad.1 hrad.2.1.le)

theorem capDiskToRounded_contMDiff (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
    ContMDiff boundaryModel boundaryModel ∞ (capDiskToRounded f M p ψ ε r hSigned Φ hMod) := by
  let := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
  have hrad := signed_disk_radii f p 2 ψ ε r hSigned
  apply (native_sublevel_lift_contMDiff_iff_original (roundedScalar f M)
    (rounded_boundary f M p 2 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
    (signed_chart_lower_regular f p 2 ψ ε r hSigned).1
    (rounded_lower_regular f M p 2 ψ ε r Φ hMod) boundaryModel
    (capDiskToRounded f M p ψ ε r hSigned Φ hMod)).mpr
  exact hSigned.1.2.2.2.2.2.1.comp_contMDiff (scaledDiskCoord_contMDiff (Real.sqrt ε))
    (scaledDiskCoord_target f p 2 ψ r (Real.sqrt ε) hSigned.1 hrad.2.2.1 hrad.2.2.2.le)

def nativeDiskCenter : StandardDiskManifold.Disk :=
  ⟨0,by simp [KnotHolonomy.Dots.SharedGeometry.closedD2]⟩

omit [T2Space S] in
theorem diskMap_native_center (f : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) : diskMap ψ R nativeDiskCenter=(p:S) := by
  change (ψ.symm (R • (0:Plane)):S)=(p:S)
  rw [smul_zero,←hCore.2.1,ψ.left_inv hCore.1]

theorem birthDiskToRounded_mfderiv_injective (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) (d : StandardDiskManifold.Disk) :
    letI := nativeRoundedChartedSpace f hBoundary p 0 ψ ε r hSigned M Φ hMod
    Injective (mfderiv boundaryModel boundaryModel
      (birthDiskToRounded f M p ψ ε r hSigned Φ hMod) d) := by
  let := nativeRoundedChartedSpace f hBoundary p 0 ψ ε r hSigned M Φ hMod
  let j := sublevelToInterior (roundedScalar f M)
    (rounded_boundary f M p 0 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
    (signed_chart_lower_regular f p 0 ψ ε r hSigned).1
  let k := birthDiskToRounded f M p ψ ε r hSigned Φ hMod
  have hj : ContMDiff boundaryModel ordinaryModel ∞ j :=
    native_sublevel_inclusion_contMDiff (roundedScalar f M)
      (rounded_boundary f M p 0 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
      (signed_chart_lower_regular f p 0 ψ ε r hSigned).1
      (rounded_lower_regular f M p 0 ψ ε r Φ hMod)
  have hk := birthDiskToRounded_contMDiff f M hBoundary p ψ ε r hSigned Φ hMod
  have he : j∘k=diskMapInterior ψ (Real.sqrt (2*ε)) := by
    funext x
    apply Subtype.ext
    rfl
  have hi : Injective (mfderiv boundaryModel ordinaryModel (j∘k) d) := by
    rw [he]
    have hrad := signed_disk_radii f p 0 ψ ε r hSigned
    exact diskMapInterior_mfderiv_injective f p 0 ψ r (Real.sqrt (2*ε)) hSigned.1
      hrad.1 hrad.2.1.le d
  have hd := mfderiv_comp d ((hj (k d)).mdifferentiableAt (by simp))
    ((hk d).mdifferentiableAt (by simp))
  rw [hd] at hi
  intro v w hvw
  apply hi
  exact congrArg (mfderiv boundaryModel ordinaryModel j (k d)) hvw

include surfaceT2 in
theorem birthDiskToRounded_isEmbedding (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) :
    Topology.IsEmbedding (birthDiskToRounded f M p ψ ε r hSigned Φ hMod) := by
  let := nativeRoundedChartedSpace f hBoundary p 0 ψ ε r hSigned M Φ hMod
  have hrad := signed_disk_radii f p 0 ψ ε r hSigned
  have hphys := (scaled_disk_chart_geometry ψ hSigned.1.2.2.2.2.2.1 hrad.1
    hSigned.1.2.2.2.2.2.2.2.1 hrad.2.1.le hSigned.1.2.2.2.2.2.2.2.2).2.1
  exact ((birthDiskToRounded_contMDiff f M hBoundary p ψ ε r hSigned Φ hMod).continuous.isClosedEmbedding
    (fun x y he => hphys.injective (congrArg (fun q:Rounded f M p ε=>(q:S)) he))).isEmbedding


theorem capDiskToRounded_mfderiv_injective (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) (d : StandardDiskManifold.Disk) :
    letI := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
    Injective (mfderiv boundaryModel boundaryModel
      (capDiskToRounded f M p ψ ε r hSigned Φ hMod) d) := by
  let := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
  let j := sublevelToInterior (roundedScalar f M)
    (rounded_boundary f M p 2 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
    (signed_chart_lower_regular f p 2 ψ ε r hSigned).1
  let k := capDiskToRounded f M p ψ ε r hSigned Φ hMod
  have hj : ContMDiff boundaryModel ordinaryModel ∞ j :=
    native_sublevel_inclusion_contMDiff (roundedScalar f M)
      (rounded_boundary f M p 2 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
      (signed_chart_lower_regular f p 2 ψ ε r hSigned).1
      (rounded_lower_regular f M p 2 ψ ε r Φ hMod)
  have hk := capDiskToRounded_contMDiff f M hBoundary p ψ ε r hSigned Φ hMod
  have he : j∘k=diskMapInterior ψ (Real.sqrt ε) := by
    funext x
    apply Subtype.ext
    rfl
  have hi : Injective (mfderiv boundaryModel ordinaryModel (j∘k) d) := by
    rw [he]
    have hrad := signed_disk_radii f p 2 ψ ε r hSigned
    exact diskMapInterior_mfderiv_injective f p 2 ψ r (Real.sqrt ε) hSigned.1
      hrad.2.2.1 hrad.2.2.2.le d
  have hd := mfderiv_comp d ((hj (k d)).mdifferentiableAt (by simp))
    ((hk d).mdifferentiableAt (by simp))
  rw [hd] at hi
  intro v w hvw
  apply hi
  exact congrArg (mfderiv boundaryModel ordinaryModel j (k d)) hvw

include surfaceT2 in
theorem capDiskToRounded_isEmbedding (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    Topology.IsEmbedding (capDiskToRounded f M p ψ ε r hSigned Φ hMod) := by
  let := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
  have hrad := signed_disk_radii f p 2 ψ ε r hSigned
  have hphys := (scaled_disk_chart_geometry ψ hSigned.1.2.2.2.2.2.1 hrad.2.2.1
    hSigned.1.2.2.2.2.2.2.2.1 hrad.2.2.2.le hSigned.1.2.2.2.2.2.2.2.2).2.1
  exact ((capDiskToRounded_contMDiff f M hBoundary p ψ ε r hSigned Φ hMod).continuous.isClosedEmbedding
    (fun x y he => hphys.injective (congrArg (fun q:Rounded f M p ε=>(q:S)) he))).isEmbedding

/-- Whole actual cap annular coordinates, with BOTH sides of the old circle. -/
def capAnnularCoord (ε : ℝ) (z : Circle×CTime ε) : Plane :=
  Real.sqrt (ε+(z.2:ℝ)) • γ z.1

theorem capAnnularCoord_positive (ε : ℝ) (hε : 0<ε) (z : Circle×CTime ε) :
    0<ε+(z.2:ℝ) := by
  have ht : -ε/2<(z.2:ℝ) := z.2.property.1
  linarith

theorem capAnnularCoord_norm_sq (ε : ℝ) (hε : 0<ε) (z : Circle×CTime ε) :
    ‖capAnnularCoord ε z‖^2=ε+(z.2:ℝ) := by
  rw [capAnnularCoord,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr (capAnnularCoord_positive ε hε z))]
  have hγ : ‖γ z.1‖=1 := KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_norm z.1
  rw [hγ,mul_one,
    Real.sq_sqrt (capAnnularCoord_positive ε hε z).le]

theorem capAnnularCoord_mem_annulus (ε : ℝ) (hε : 0<ε) (z : Circle×CTime ε) :
    capAnnularCoord ε z∈annulus ε := by
  change ε/2<‖capAnnularCoord ε z‖^2 ∧ ‖capAnnularCoord ε z‖^2<3*ε/2
  rw [capAnnularCoord_norm_sq ε hε]
  have hl : -ε/2<(z.2:ℝ) := z.2.property.1
  have hr : (z.2:ℝ)<ε/2 := z.2.property.2
  constructor <;> linarith

theorem capAnnularCoord_contMDiff (ε : ℝ) (hε : 0<ε) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) ordinaryModel ∞ (capAnnularCoord ε) := by
  have ht : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z:Circle×CTime ε=>(z.2:ℝ)) :=
    (contMDiff_subtype_val (U:=collarOpen ε)).comp contMDiff_snd
  have hb : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z:Circle×CTime ε=>ε+(z.2:ℝ)) := (contMDiff_const (c:=ε)).add ht
  have hr : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z:Circle×CTime ε=>Real.sqrt (ε+(z.2:ℝ))) := by
    intro z
    exact (Real.contDiffAt_sqrt (capAnnularCoord_positive ε hε z).ne').contMDiffAt.comp z (hb z)
  have hc : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) ordinaryModel ∞
      (fun z:Circle×CTime ε=>γ z.1) :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp contMDiff_fst
  exact hr.smul hc

omit [T2Space S] in
theorem capAnnularCoord_target (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) (z : Circle×CTime ε) : capAnnularCoord ε z∈ψ.target := by
  apply hSigned.1.2.2.2.2.2.2.2.2
  rw [Metric.mem_closedBall,dist_zero_right]
  have ht := (capAnnularCoord_mem_annulus ε hSigned.2.1 z).2
  have hs := hSigned.2.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  nlinarith [norm_nonneg (capAnnularCoord ε z)]

def capAnnularMapInterior (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (z : Circle×CTime ε) : SurfaceInterior S := ψ.symm (capAnnularCoord ε z)

theorem capAnnularMapInterior_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) ordinaryModel ∞ (capAnnularMapInterior ψ ε) :=
  hSigned.1.2.2.2.2.1.comp_contMDiff (capAnnularCoord_contMDiff ε hSigned.2.1)
    (capAnnularCoord_target f p ψ ε r hSigned)

def capAnnularToRounded (f M : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) : Circle×CTime ε→Rounded f M p ε := fun z =>
  ⟨circleCollar ψ ε z,by
    exact (cap_chart_strict f p ψ ε r hSigned M Φ hMod
      (capAnnularMapInterior ψ ε z) (ψ.map_target (capAnnularCoord_target f p ψ ε r hSigned z))).le⟩

def capAnnularTubeOpen (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) : TopologicalSpace.Opens (Rounded f M p ε) :=
  ⟨(sublevelToInterior (roundedScalar f M) (rounded_boundary f M p 2 ψ ε r Φ hMod hBoundary)
      (f (p:S)-ε) (signed_chart_lower_regular f p 2 ψ ε r hSigned).1) ⁻¹'
    (ψ.source∩ψ ⁻¹' annulus ε),by
    have ho : IsOpen (annulus ε) :=
      (isOpen_lt continuous_const (continuous_norm.pow 2)).inter
        (isOpen_lt (continuous_norm.pow 2) continuous_const)
    exact (ψ.isOpen_inter_preimage ho).preimage (sublevelToInterior_continuous (roundedScalar f M)
      (rounded_boundary f M p 2 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
      (signed_chart_lower_regular f p 2 ψ ε r hSigned).1)⟩

theorem capAnnularToRounded_contMDiff (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) boundaryModel ∞
      (capAnnularToRounded f M p ψ ε r hSigned Φ hMod) := by
  let := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
  apply (native_sublevel_lift_contMDiff_iff_original (roundedScalar f M)
    (rounded_boundary f M p 2 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
    (signed_chart_lower_regular f p 2 ψ ε r hSigned).1
    (rounded_lower_regular f M p 2 ψ ε r Φ hMod) ((𝓡 1).prod 𝓘(ℝ))
    (capAnnularToRounded f M p ψ ε r hSigned Φ hMod)).mpr
  exact hSigned.1.2.2.2.2.2.1.comp_contMDiff (capAnnularCoord_contMDiff ε hSigned.2.1)
    (capAnnularCoord_target f p ψ ε r hSigned)

theorem capAnnularToRounded_mem_tube (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) (z : Circle×CTime ε) :
    capAnnularToRounded f M p ψ ε r hSigned Φ hMod z∈
      capAnnularTubeOpen f M hBoundary p ψ ε r hSigned Φ hMod := by
  have ht := capAnnularCoord_target f p ψ ε r hSigned z
  have he : sublevelToInterior (roundedScalar f M)
      (rounded_boundary f M p 2 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
      (signed_chart_lower_regular f p 2 ψ ε r hSigned).1
      (capAnnularToRounded f M p ψ ε r hSigned Φ hMod z)=ψ.symm (capAnnularCoord ε z) := by
    apply Subtype.ext
    rfl
  change _∈ψ.source∩ψ ⁻¹' annulus ε
  rw [he]
  refine ⟨ψ.map_target ht,?_⟩
  change ψ (ψ.symm (capAnnularCoord ε z))∈annulus ε
  rw [ψ.right_inv ht]
  exact capAnnularCoord_mem_annulus ε hSigned.2.1 z

/-- Actual radial reconstruction at NONZERO plane points; no polar inverse at the center. -/
theorem ambientDirection_reconstruction (w : Plane) (hw : w≠0) :
    γ (StandardDiskManifold.ambientInverse w).1=‖w‖⁻¹ • w := by
  have hc : Complex.orthonormalBasisOneI.repr.symm w≠0 := by
    intro h
    apply hw
    have hh := congrArg Complex.orthonormalBasisOneI.repr h
    simpa only [LinearIsometryEquiv.apply_symm_apply,map_zero] using hh
  simp only [γ,KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates,
    StandardDiskManifold.ambientInverse,PuncturedTorusSmoothCoordinates.totalDirection,
    dite_eq_right hc,PuncturedTorusSmoothCoordinates.normalizedDirection,map_smul,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.apply_symm_apply]

abbrev CapTube (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :=
  capAnnularTubeOpen f M hBoundary p ψ ε r hSigned Φ hMod

def capTubeInterior (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ)
    (q : CapTube f M hBoundary p ψ ε r hSigned Φ hMod) : SurfaceInterior S :=
  sublevelToInterior (roundedScalar f M) (rounded_boundary f M p 2 ψ ε r Φ hMod hBoundary)
    (f (p:S)-ε) (signed_chart_lower_regular f p 2 ψ ε r hSigned).1 q.val

theorem capTube_coordinate_nonzero (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ)
    (q : CapTube f M hBoundary p ψ ε r hSigned Φ hMod) :
    ψ (capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod q)≠0 := by
  intro he
  have hh : ε/2<‖ψ (capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod q)‖^2 := q.property.2.1
  rw [he,norm_zero] at hh
  have hε := hSigned.2.1
  nlinarith

def capAnnularForward (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    Circle×CTime ε→CapTube f M hBoundary p ψ ε r hSigned Φ hMod := fun z =>
  ⟨capAnnularToRounded f M p ψ ε r hSigned Φ hMod z,
    capAnnularToRounded_mem_tube f M hBoundary p ψ ε r hSigned Φ hMod z⟩

def capAnnularInverse (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ)
    (q : CapTube f M hBoundary p ψ ε r hSigned Φ hMod) : Circle×CTime ε :=
  ((capInverseCoord ψ ε (capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod q)).1,
    ⟨‖ψ (capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod q)‖^2-ε,by
      have hl : ε/2<‖ψ (capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod q)‖^2 := q.property.2.1
      have hr : ‖ψ (capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod q)‖^2<3*ε/2 := q.property.2.2
      change -ε/2<_ ∧ _<ε/2
      constructor <;> linarith⟩)

theorem capAnnularInverse_leftInverse (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    LeftInverse (capAnnularInverse f M hBoundary p ψ ε r hSigned Φ hMod)
      (capAnnularForward f M hBoundary p ψ ε r hSigned Φ hMod) := by
  intro z
  have he : capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod
      (capAnnularForward f M hBoundary p ψ ε r hSigned Φ hMod z)=
      ψ.symm (capAnnularCoord ε z) := by
    apply Subtype.ext
    rfl
  have ht := capAnnularCoord_target f p ψ ε r hSigned z
  apply Prod.ext
  · change (StandardDiskManifold.ambientInverse
      (ψ (capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod
        (capAnnularForward f M hBoundary p ψ ε r hSigned Φ hMod z)))).1=z.1
    rw [he,ψ.right_inv ht]
    change PuncturedTorusSmoothCoordinates.totalDirection
      (Complex.orthonormalBasisOneI.repr.symm
        (Real.sqrt (ε+(z.2:ℝ)) • Complex.orthonormalBasisOneI.repr (z.1:ℂ)))=z.1
    rw [map_smul,LinearIsometryEquiv.symm_apply_apply,
      PuncturedTorusSmoothCoordinates.totalDirection_pos_smul _
        (Real.sqrt_pos.mpr (capAnnularCoord_positive ε hSigned.2.1 z))]
  · apply Subtype.ext
    change ‖ψ (capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod
      (capAnnularForward f M hBoundary p ψ ε r hSigned Φ hMod z))‖^2-ε=(z.2:ℝ)
    rw [he,ψ.right_inv ht,capAnnularCoord_norm_sq ε hSigned.2.1]
    ring

theorem capAnnularInverse_rightInverse (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    RightInverse (capAnnularInverse f M hBoundary p ψ ε r hSigned Φ hMod)
      (capAnnularForward f M hBoundary p ψ ε r hSigned Φ hMod) := by
  intro q
  let w := ψ (capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod q)
  have hw : w≠0 := capTube_coordinate_nonzero f M hBoundary p ψ ε r hSigned Φ hMod q
  have hc : capAnnularCoord ε (capAnnularInverse f M hBoundary p ψ ε r hSigned Φ hMod q)=w := by
    change Real.sqrt (ε+(‖w‖^2-ε)) • γ (StandardDiskManifold.ambientInverse w).1=w
    have harg : ε+(‖w‖^2-ε)=‖w‖^2 := by ring
    rw [harg,Real.sqrt_sq (norm_nonneg w),ambientDirection_reconstruction w hw,
      smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw),one_smul]
  apply Subtype.ext
  apply Subtype.ext
  change (ψ.symm (capAnnularCoord ε
    (capAnnularInverse f M hBoundary p ψ ε r hSigned Φ hMod q)):S)=q.val.val
  rw [hc]
  exact congrArg Subtype.val (ψ.left_inv q.property.1)

theorem capAnnularForward_contMDiff (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) boundaryModel ∞
      (capAnnularForward f M hBoundary p ψ ε r hSigned Φ hMod) := by
  let := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
  exact (ContMDiff.subtypeVal_comp_iff (capAnnularTubeOpen f M hBoundary p ψ ε r hSigned Φ hMod)
    (capAnnularForward f M hBoundary p ψ ε r hSigned Φ hMod)).mp
    (capAnnularToRounded_contMDiff f M hBoundary p ψ ε r hSigned Φ hMod)

theorem capAnnularInverse_contMDiff (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
    ContMDiff boundaryModel ((𝓡 1).prod 𝓘(ℝ)) ∞
      (capAnnularInverse f M hBoundary p ψ ε r hSigned Φ hMod) := by
  let := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
  let qI := capTubeInterior f M hBoundary p ψ ε r hSigned Φ hMod
  have hqI : ContMDiff boundaryModel ordinaryModel ∞ qI :=
    (native_sublevel_inclusion_contMDiff (roundedScalar f M)
      (rounded_boundary f M p 2 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
      (signed_chart_lower_regular f p 2 ψ ε r hSigned).1
      (rounded_lower_regular f M p 2 ψ ε r Φ hMod)).comp contMDiff_subtype_val
  have hInv := capInverseCoord_contMDiffOn ψ hSigned.1.2.2.2.1 ε
  have hk := hInv.comp_contMDiff hqI (fun q => ⟨q.property.1,
    capTube_coordinate_nonzero f M hBoundary p ψ ε r hSigned Φ hMod q⟩)
  have h1 : ContMDiff boundaryModel (𝓡 1) ∞
      (fun q => (capAnnularInverse f M hBoundary p ψ ε r hSigned Φ hMod q).1) := by
    change ContMDiff boundaryModel (𝓡 1) ∞
      (fun q => (capInverseCoord ψ ε (qI q)).1)
    exact contMDiff_fst.comp hk
  have h2 : ContMDiff boundaryModel 𝓘(ℝ) ∞
      (fun q => (capAnnularInverse f M hBoundary p ψ ε r hSigned Φ hMod q).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (collarOpen ε) _).mp
    exact contMDiff_snd.comp hk
  exact h1.prodMk h2

/-- BOTH sides of the old cap circle are an actual native ordinary annulus in SAME G. -/
def capAnnularDiffeomorph (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
    Diffeomorph ((𝓡 1).prod 𝓘(ℝ)) boundaryModel (Circle×CTime ε)
      (CapTube f M hBoundary p ψ ε r hSigned Φ hMod) ∞ := by
  letI := nativeRoundedChartedSpace f hBoundary p 2 ψ ε r hSigned M Φ hMod
  exact {
    toEquiv := ⟨capAnnularForward f M hBoundary p ψ ε r hSigned Φ hMod,
      capAnnularInverse f M hBoundary p ψ ε r hSigned Φ hMod,
      capAnnularInverse_leftInverse f M hBoundary p ψ ε r hSigned Φ hMod,
      capAnnularInverse_rightInverse f M hBoundary p ψ ε r hSigned Φ hMod⟩
    contMDiff_toFun := capAnnularForward_contMDiff f M hBoundary p ψ ε r hSigned Φ hMod
    contMDiff_invFun := capAnnularInverse_contMDiff f M hBoundary p ψ ε r hSigned Φ hMod }

/-- Actual birth two-sided collar, with normal measured on BOTH sides before restricting to G. -/
def birthAnnularTime : TopologicalSpace.Opens ℝ := ⟨Ioo (-(1/4:ℝ)) (1/4),isOpen_Ioo⟩
abbrev BirthTime := birthAnnularTime

def birthAnnularCoord (ε : ℝ) (z : Circle×BirthTime) : Plane :=
  (Real.sqrt (2*ε)*(1-(z.2:ℝ))) • γ z.1

theorem birthAnnular_radius_positive (ε : ℝ) (hε : 0<ε) (z : Circle×BirthTime) :
    0<Real.sqrt (2*ε)*(1-(z.2:ℝ)) := by
  have ht : (z.2:ℝ)<1/4 := z.2.property.2
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)

theorem birthAnnular_norm_sq (ε : ℝ) (hε : 0<ε) (z : Circle×BirthTime) :
    ‖birthAnnularCoord ε z‖^2=2*ε*(1-(z.2:ℝ))^2 := by
  have hγ : ‖γ z.1‖=1 := KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_norm z.1
  rw [birthAnnularCoord,norm_smul,Real.norm_eq_abs,
    abs_of_pos (birthAnnular_radius_positive ε hε z),hγ,mul_one,mul_pow,
    Real.sq_sqrt (show 0≤2*ε by positivity)]

theorem birthAnnular_norm_sq_bound (ε : ℝ) (hε : 0<ε) (z : Circle×BirthTime) :
    ‖birthAnnularCoord ε z‖^2<25*ε/8 := by
  rw [birthAnnular_norm_sq ε hε]
  have hl : -(1/4:ℝ)<(z.2:ℝ) := z.2.property.1
  have hr : (z.2:ℝ)<1/4 := z.2.property.2
  have hh : (1-(z.2:ℝ))^2<25/16 := by nlinarith
  have hm := mul_lt_mul_of_pos_left hh (show 0<2*ε by positivity)
  nlinarith

theorem birthAnnularCoord_contMDiff (ε : ℝ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) ordinaryModel ∞ (birthAnnularCoord ε) := by
  have ht : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z:Circle×BirthTime=>(z.2:ℝ)) :=
    (contMDiff_subtype_val (U:=birthAnnularTime)).comp contMDiff_snd
  have hρ : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z:Circle×BirthTime=>Real.sqrt (2*ε)*(1-(z.2:ℝ))) :=
    (contMDiff_const (c:=Real.sqrt (2*ε))).mul ((contMDiff_const (c:=(1:ℝ))).sub ht)
  exact hρ.smul (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp contMDiff_fst)

omit [T2Space S] in
theorem birthAnnularCoord_target (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) (z : Circle×BirthTime) : birthAnnularCoord ε z∈ψ.target := by
  apply hSigned.1.2.2.2.2.2.2.2.2
  rw [Metric.mem_closedBall,dist_zero_right]
  have hn := birthAnnular_norm_sq_bound ε hSigned.2.1 z
  have hs := hSigned.2.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  nlinarith [norm_nonneg (birthAnnularCoord ε z)]

def birthAnnularMap (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (z : Circle×BirthTime) : S := (ψ.symm (birthAnnularCoord ε z):S)

theorem birthAnnularMap_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) boundaryModel ∞ (birthAnnularMap ψ ε) :=
  hSigned.1.2.2.2.2.2.1.comp_contMDiff (birthAnnularCoord_contMDiff ε)
    (birthAnnularCoord_target f p ψ ε r hSigned)

theorem birthAnnularMap_rounded_value (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) (z : Circle×BirthTime) :
    f (birthAnnularMap ψ ε z)-M (birthAnnularMap ψ ε z)=
      f (p:S)-ε+birthNormalValue ε (z.2:ℝ) := by
  have ht := birthAnnularCoord_target f p ψ ε r hSigned z
  have hf := hSigned.1.2.2.2.2.2.2.1 (ψ.symm (birthAnnularCoord ε z)) (ψ.map_target ht)
  have hm := hMod.2.2.2.1 (ψ.symm (birthAnnularCoord ε z)) (ψ.map_target ht)
  rw [ψ.right_inv ht] at hf hm
  have hε := hSigned.2.1
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hn := birthAnnular_norm_sq_bound ε hε z
  have hcut : ‖birthAnnularCoord ε z‖^2/r^2≤1 :=
    (div_le_one (sq_pos_of_pos hr)).mpr (by linarith [hSigned.2.2.1])
  have hQ : Q 0 (birthAnnularCoord ε z)=‖birthAnnularCoord ε z‖^2 := by
    rw [plane_norm_squared]
    simp only [Q,Fin.val_zero,ite_true]
  dsimp only [birthAnnularMap]
  rw [hf,hm,hQ]
  simp only [modelBump,Fin.val_zero,show (0:ℕ)≠1 by norm_num,ite_false,χ_one hcut,mul_one]
  rw [birthAnnular_norm_sq ε hε]
  unfold birthNormalValue
  ring

/-- The SAME actual birth annular map crosses the actual g boundary exactly at inward time zero. -/
theorem birthAnnularMap_rounded_cut_iff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) (z : Circle×BirthTime) :
    f (birthAnnularMap ψ ε z)-M (birthAnnularMap ψ ε z)≤f (p:S)-ε ↔ 0≤(z.2:ℝ) := by
  rw [birthAnnularMap_rounded_value f p ψ ε r hSigned M Φ hMod z]
  have ht : (z.2:ℝ)<1/4 := z.2.property.2
  have hcoeff : 0<2*ε*(2-(z.2:ℝ)) := mul_pos
    (show 0<2*ε by have hε:=hSigned.2.1; positivity) (by linarith)
  have hn : birthNormalValue ε (z.2:ℝ)= -(2*ε*(2-(z.2:ℝ)))*(z.2:ℝ) := by
    unfold birthNormalValue
    ring
  rw [hn]
  constructor
  · intro hh
    by_contra hbad
    have hm := mul_neg_of_pos_of_neg hcoeff (lt_of_not_ge hbad)
    linarith
  · intro hh
    have hm := mul_nonneg hcoeff.le hh
    linarith

theorem birthAnnularMap_boundary_normal_derivative (ε : ℝ) (hε : 0<ε) :
    HasDerivAt (birthNormalValue ε) (-4*ε) 0 ∧ -4*ε<0 := by
  exact ⟨by simpa using birthNormalValue_hasDerivAt ε 0,by linarith⟩

/-- The WHOLE original two-sided birth annulus, before its actual g-cut. -/
def birthOriginalTubeOpen (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) :
    TopologicalSpace.Opens (SurfaceInterior S) :=
  ⟨ψ.source∩ψ ⁻¹' {w:Plane | 3*Real.sqrt (2*ε)/4<‖w‖ ∧ ‖w‖<5*Real.sqrt (2*ε)/4},by
    exact ψ.isOpen_inter_preimage
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))⟩
abbrev BirthOriginalTube (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) :=
  birthOriginalTubeOpen ψ ε

def birthAnnularInterior (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (z : Circle×BirthTime) : SurfaceInterior S := ψ.symm (birthAnnularCoord ε z)

theorem birthAnnularInterior_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) ordinaryModel ∞ (birthAnnularInterior ψ ε) :=
  hSigned.1.2.2.2.2.1.comp_contMDiff (birthAnnularCoord_contMDiff ε)
    (birthAnnularCoord_target f p ψ ε r hSigned)

theorem birthAnnularInterior_mem_tube (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) (z : Circle×BirthTime) :
    birthAnnularInterior ψ ε z∈birthOriginalTubeOpen ψ ε := by
  have ht := birthAnnularCoord_target f p ψ ε r hSigned z
  refine ⟨ψ.map_target ht,?_⟩
  change 3*Real.sqrt (2*ε)/4<‖ψ (ψ.symm (birthAnnularCoord ε z))‖ ∧
    ‖ψ (ψ.symm (birthAnnularCoord ε z))‖<5*Real.sqrt (2*ε)/4
  rw [ψ.right_inv ht,birthAnnularCoord,norm_smul,Real.norm_eq_abs,
    abs_of_pos (birthAnnular_radius_positive ε hSigned.2.1 z),
    gamma_norm,mul_one]
  have hR : 0<Real.sqrt (2*ε) := Real.sqrt_pos.mpr (by have hε:=hSigned.2.1; positivity)
  have hl : -(1/4:ℝ)<(z.2:ℝ) := z.2.property.1
  have hr : (z.2:ℝ)<1/4 := z.2.property.2
  constructor <;> nlinarith

def birthOriginalForward (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) : Circle×BirthTime→BirthOriginalTube ψ ε := fun z =>
  ⟨birthAnnularInterior ψ ε z,birthAnnularInterior_mem_tube f p ψ ε r hSigned z⟩

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem birthOriginalTube_coordinate_nonzero (ε : ℝ) (hε : 0<ε)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (q : BirthOriginalTube ψ ε) :
    ψ q.val≠0 := by
  intro hh
  have hl : 3*Real.sqrt (2*ε)/4<‖ψ q.val‖ := q.property.2.1
  rw [hh,norm_zero] at hl
  have hR : 0<Real.sqrt (2*ε) := Real.sqrt_pos.mpr (by positivity)
  linarith

def birthOriginalInverse (ε : ℝ) (hε : 0<ε)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (q : BirthOriginalTube ψ ε) :
    Circle×BirthTime :=
  ((StandardDiskManifold.ambientInverse (ψ q.val)).1,
    ⟨1-‖ψ q.val‖/Real.sqrt (2*ε),by
      have hR : 0<Real.sqrt (2*ε) := Real.sqrt_pos.mpr (by positivity)
      have hl : 3*Real.sqrt (2*ε)/4<‖ψ q.val‖ := q.property.2.1
      have hr : ‖ψ q.val‖<5*Real.sqrt (2*ε)/4 := q.property.2.2
      have hl' : 3/4<‖ψ q.val‖/Real.sqrt (2*ε) := (lt_div_iff₀ hR).mpr (by linarith)
      have hr' : ‖ψ q.val‖/Real.sqrt (2*ε)<5/4 := (div_lt_iff₀ hR).mpr (by linarith)
      change -(1/4:ℝ)<_ ∧ _<1/4
      constructor <;> linarith⟩)

theorem birthOriginalInverse_leftInverse (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) :
    LeftInverse (birthOriginalInverse ε hSigned.2.1 ψ)
      (birthOriginalForward f p ψ ε r hSigned) := by
  intro z
  have ht := birthAnnularCoord_target f p ψ ε r hSigned z
  have hR : 0<Real.sqrt (2*ε) := Real.sqrt_pos.mpr (by have hε:=hSigned.2.1; positivity)
  apply Prod.ext
  · change (StandardDiskManifold.ambientInverse
      (ψ (ψ.symm (birthAnnularCoord ε z)))).1=z.1
    rw [ψ.right_inv ht]
    change PuncturedTorusSmoothCoordinates.totalDirection
      (Complex.orthonormalBasisOneI.repr.symm
        ((Real.sqrt (2*ε)*(1-(z.2:ℝ))) • Complex.orthonormalBasisOneI.repr (z.1:ℂ)))=z.1
    rw [map_smul,LinearIsometryEquiv.symm_apply_apply,
      PuncturedTorusSmoothCoordinates.totalDirection_pos_smul _
        (birthAnnular_radius_positive ε hSigned.2.1 z)]
  · apply Subtype.ext
    change 1-‖ψ (ψ.symm (birthAnnularCoord ε z))‖/Real.sqrt (2*ε)=(z.2:ℝ)
    rw [ψ.right_inv ht,birthAnnularCoord,norm_smul,Real.norm_eq_abs,
      abs_of_pos (birthAnnular_radius_positive ε hSigned.2.1 z),
      gamma_norm,mul_one]
    field_simp [hR.ne']
    ring

theorem birthOriginalInverse_rightInverse (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) :
    RightInverse (birthOriginalInverse ε hSigned.2.1 ψ)
      (birthOriginalForward f p ψ ε r hSigned) := by
  intro q
  have hw := birthOriginalTube_coordinate_nonzero ε hSigned.2.1 ψ q
  have hR : 0<Real.sqrt (2*ε) := Real.sqrt_pos.mpr (by have hε:=hSigned.2.1; positivity)
  have hc : birthAnnularCoord ε (birthOriginalInverse ε hSigned.2.1 ψ q)=ψ q.val := by
    change (Real.sqrt (2*ε)*(1-(1-‖ψ q.val‖/Real.sqrt (2*ε)))) •
      γ (StandardDiskManifold.ambientInverse (ψ q.val)).1=ψ q.val
    have he : Real.sqrt (2*ε)*(1-(1-‖ψ q.val‖/Real.sqrt (2*ε)))=‖ψ q.val‖ := by
      field_simp [hR.ne']
      ring
    rw [he,ambientDirection_reconstruction _ hw,smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw),one_smul]
  apply Subtype.ext
  change ψ.symm (birthAnnularCoord ε (birthOriginalInverse ε hSigned.2.1 ψ q))=q.val
  rw [hc,ψ.left_inv q.property.1]

theorem birthOriginalForward_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) ordinaryModel ∞ (birthOriginalForward f p ψ ε r hSigned) :=
  (ContMDiff.subtypeVal_comp_iff (birthOriginalTubeOpen ψ ε) _).mp
    (birthAnnularInterior_contMDiff f p ψ ε r hSigned)

theorem birthOriginalInverse_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) :
    ContMDiff ordinaryModel ((𝓡 1).prod 𝓘(ℝ)) ∞ (birthOriginalInverse ε hSigned.2.1 ψ) := by
  have hc : ContMDiff ordinaryModel ordinaryModel ∞ (fun q:BirthOriginalTube ψ ε=>ψ q.val) :=
    hSigned.1.2.2.2.1.comp_contMDiff contMDiff_subtype_val (fun q=>q.property.1)
  have h1 : ContMDiff ordinaryModel (𝓡 1) ∞
      (fun q:BirthOriginalTube ψ ε=>(birthOriginalInverse ε hSigned.2.1 ψ q).1) := by
    intro q
    change ContMDiffAt ordinaryModel (𝓡 1) ∞
      (fun q:BirthOriginalTube ψ ε=>(StandardDiskManifold.ambientInverse (ψ q.val)).1) q
    have hfull : ContMDiffAt ordinaryModel ((𝓡 1).prod 𝓘(ℝ)) ∞
        (fun q:BirthOriginalTube ψ ε=>StandardDiskManifold.ambientInverse (ψ q.val)) q :=
      (StandardDiskManifold.ambientInverse_contMDiffAt (ψ q.val)
        (birthOriginalTube_coordinate_nonzero ε hSigned.2.1 ψ q)).comp q (hc q)
    exact contMDiff_fst.contMDiffAt.comp q hfull
  have hn : ContMDiff ordinaryModel 𝓘(ℝ) ∞ (fun q:BirthOriginalTube ψ ε=>‖ψ q.val‖) := by
    intro q
    exact (contDiffAt_norm ℝ (birthOriginalTube_coordinate_nonzero ε hSigned.2.1 ψ q)).contMDiffAt.comp q (hc q)
  have h2 : ContMDiff ordinaryModel 𝓘(ℝ) ∞
      (fun q:BirthOriginalTube ψ ε=>(birthOriginalInverse ε hSigned.2.1 ψ q).2) := by
    apply (ContMDiff.subtypeVal_comp_iff birthAnnularTime _).mp
    change ContMDiff ordinaryModel 𝓘(ℝ) ∞
      (fun q:BirthOriginalTube ψ ε=>1-‖ψ q.val‖/Real.sqrt (2*ε))
    simpa only [div_eq_mul_inv,Pi.mul_apply,Pi.sub_apply,mul_comm] using
      (contMDiff_const (c:=(1:ℝ))).sub ((contMDiff_const (c:=(Real.sqrt (2*ε))⁻¹)).mul hn)
  exact h1.prodMk h2

/-- BOTH original annular sides and whole Circle, native smooth inverse with its actual source guards. -/
def birthOriginalAnnularDiffeomorph (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) :
    Diffeomorph ((𝓡 1).prod 𝓘(ℝ)) ordinaryModel
      (Circle×BirthTime) (BirthOriginalTube ψ ε) ∞ where
  toEquiv := ⟨birthOriginalForward f p ψ ε r hSigned,birthOriginalInverse ε hSigned.2.1 ψ,
    birthOriginalInverse_leftInverse f p ψ ε r hSigned,birthOriginalInverse_rightInverse f p ψ ε r hSigned⟩
  contMDiff_toFun := birthOriginalForward_contMDiff f p ψ ε r hSigned
  contMDiff_invFun := birthOriginalInverse_contMDiff f p ψ ε r hSigned


/-- Literal image of the WHOLE closed radial disk, using the actual source/target guards. -/
theorem diskMap_whole_range (f : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r) :
    range (diskMap ψ R)=imageψ ψ (Metric.closedBall 0 R) := by
  ext q
  constructor
  · rintro ⟨d,rfl⟩
    refine ⟨scaledDiskCoord R d,⟨scaledDiskCoord_target f p idx ψ r R hCore hR hRr d,?_⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,scaledDiskCoord,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    have hd := StandardDiskManifold.disk_norm_le_one d
    nlinarith
  · rintro ⟨w,⟨hw,hBall⟩,rfl⟩
    have hn : ‖w‖≤R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hBall
    have hd : R⁻¹ • w∈KnotHolonomy.Dots.SharedGeometry.closedD2 := by
      rw [KnotHolonomy.Dots.SharedGeometry.closedD2,Metric.mem_closedBall,dist_zero_right]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
      have hh := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hR.le)
      simpa only [inv_mul_cancel₀ hR.ne'] using hh
    refine ⟨⟨R⁻¹ • w,hd⟩,?_⟩
    change (ψ.symm (R • (R⁻¹ • w)):S)=(ψ.symm w:S)
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]

/-- Literal WHOLE attaching circle, with no missing angular parameter. -/
def diskBoundaryMap (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (R : ℝ) (z : Circle) : S :=
  diskMap ψ R (StandardDiskManifold.boundaryCircle z)

theorem diskBoundaryMap_whole_range (f : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r) :
    range (diskBoundaryMap ψ R)=imageψ ψ (Metric.sphere 0 R) := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨R • γ z,⟨scaledDiskCoord_target f p idx ψ r R hCore hR hRr
      (StandardDiskManifold.boundaryCircle z),?_⟩,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR,
      gamma_norm,mul_one]
  · rintro ⟨w,⟨hw,hSphere⟩,rfl⟩
    have hn : ‖w‖=R := by simpa only [Metric.mem_sphere,dist_zero_right] using hSphere
    have hu : ‖R⁻¹ • w‖=1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),hn,inv_mul_cancel₀ hR.ne']
    obtain ⟨z,hz⟩ := KnotHolonomy.Dots.SharedGeometry.exists_circlePoint_of_norm_eq_one _ hu
    refine ⟨z,?_⟩
    change (ψ.symm (R • γ z):S)=(ψ.symm w:S)
    have hz' : γ z=R⁻¹ • w := hz
    rw [hz',smul_smul,mul_inv_cancel₀ hR.ne',one_smul]

theorem diskMap_whole_image_compact (f : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r) :
    IsCompact (range (diskMap ψ R)) := by
  have hF : ContMDiff boundaryModel boundaryModel ∞ (diskMap ψ R) :=
    hCore.2.2.2.2.2.1.comp_contMDiff (scaledDiskCoord_contMDiff R)
      (scaledDiskCoord_target f p idx ψ r R hCore hR hRr)
  simpa only [Set.image_univ] using
    (isCompact_univ : IsCompact (univ : Set StandardDiskManifold.Disk)).image hF.continuous

/-- Actual full birth component and EMPTY attaching seam on the original raw carrier. -/
theorem birth_whole_carrier (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) :
    {q:S | f q-M q≤f (p:S)-ε}={q:S | f q≤f (p:S)-ε}∪range (diskMap ψ (Real.sqrt (2*ε))) ∧
    Disjoint {q:S | f q≤f (p:S)-ε} (range (diskMap ψ (Real.sqrt (2*ε)))) := by
  have hc := modification_endpoint_coverage f p 0 ψ ε r hSigned M Φ hMod
  change _ ∧ _ at hc
  have hr := signed_disk_radii f p 0 ψ ε r hSigned
  rw [diskMap_whole_range f p 0 ψ r (Real.sqrt (2*ε)) hSigned.1 hr.1 hr.2.1.le]
  exact hc

/-- Actual full cap cell and EXACT entire attaching circle on the original raw carrier. -/
theorem cap_whole_carrier (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    {q:S | f q-M q≤f (p:S)-ε}={q:S | f q≤f (p:S)-ε}∪range (diskMap ψ (Real.sqrt ε)) ∧
    {q:S | f q≤f (p:S)-ε}∩range (diskMap ψ (Real.sqrt ε))=
      range (diskBoundaryMap ψ (Real.sqrt ε)) := by
  have hc := modification_endpoint_coverage f p 2 ψ ε r hSigned M Φ hMod
  change _ ∧ _ at hc
  have hr := signed_disk_radii f p 2 ψ ε r hSigned
  rw [diskMap_whole_range f p 2 ψ r (Real.sqrt ε) hSigned.1 hr.2.2.1 hr.2.2.2.le,
    diskBoundaryMap_whole_range f p 2 ψ r (Real.sqrt ε) hSigned.1 hr.2.2.1 hr.2.2.2.le]
  exact hc


/-- The genuine ordinary-center target: actual signed-chart source and actual open radial disk. -/
def diskOrdinaryCenterOpen (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (R : ℝ) :
    TopologicalSpace.Opens (SurfaceInterior S) :=
  ⟨ψ.source∩ψ ⁻¹' Metric.ball 0 R,ψ.isOpen_inter_preimage Metric.isOpen_ball⟩
abbrev DiskOrdinaryCenter (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (R : ℝ) :=
  diskOrdinaryCenterOpen ψ R

omit [T2Space S] in
theorem diskOrdinaryCenter_coordinate_target (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r)
    (w : StandardDiskManifold.interiorOpen) : R • (w:Plane)∈ψ.target := by
  apply hCore.2.2.2.2.2.2.2.2
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  have hw : ‖(w:Plane)‖<1 := by simpa only [StandardDiskManifold.interiorOpen,TopologicalSpace.Opens.mem_mk,Metric.mem_ball,dist_zero_right] using w.property
  have hr := hCore.2.2.2.2.2.2.2.1
  nlinarith

def diskOrdinaryCenterForward (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r) :
    StandardDiskManifold.interiorOpen→DiskOrdinaryCenter ψ R := fun w =>
  ⟨ψ.symm (R • (w:Plane)),by
    have ht := diskOrdinaryCenter_coordinate_target f p idx ψ r R hCore hR hRr w
    refine ⟨ψ.map_target ht,?_⟩
    change ψ (ψ.symm (R • (w:Plane)))∈Metric.ball 0 R
    rw [ψ.right_inv ht,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    have hw : ‖(w:Plane)‖<1 := by simpa only [StandardDiskManifold.interiorOpen,TopologicalSpace.Opens.mem_mk,Metric.mem_ball,dist_zero_right] using w.property
    nlinarith⟩

def diskOrdinaryCenterInverse (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (R : ℝ) (hR : 0<R) (q : DiskOrdinaryCenter ψ R) : StandardDiskManifold.interiorOpen :=
  ⟨R⁻¹ • ψ q.val,by
    simp only [StandardDiskManifold.interiorOpen,TopologicalSpace.Opens.mem_mk,Metric.mem_ball,dist_zero_right]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    have hn : ‖ψ q.val‖<R := by simpa only [Set.mem_preimage,Metric.mem_ball,dist_zero_right] using q.property.2
    have hh := mul_lt_mul_of_pos_left hn (inv_pos.mpr hR)
    simpa only [inv_mul_cancel₀ hR.ne'] using hh⟩

theorem diskOrdinaryCenterInverse_leftInverse (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r) :
    LeftInverse (diskOrdinaryCenterInverse ψ R hR)
      (diskOrdinaryCenterForward f p idx ψ r R hCore hR hRr) := by
  intro w
  apply Subtype.ext
  change R⁻¹ • ψ (ψ.symm (R • (w:Plane)))=(w:Plane)
  rw [ψ.right_inv (diskOrdinaryCenter_coordinate_target f p idx ψ r R hCore hR hRr w),
    smul_smul,inv_mul_cancel₀ hR.ne',one_smul]

theorem diskOrdinaryCenterInverse_rightInverse (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r) :
    RightInverse (diskOrdinaryCenterInverse ψ R hR)
      (diskOrdinaryCenterForward f p idx ψ r R hCore hR hRr) := by
  intro q
  apply Subtype.ext
  change ψ.symm (R • (R⁻¹ • ψ q.val))=q.val
  rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul,ψ.left_inv q.property.1]

theorem diskOrdinaryCenterForward_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r) :
    ContMDiff ordinaryModel ordinaryModel ∞
      (diskOrdinaryCenterForward f p idx ψ r R hCore hR hRr) := by
  apply (ContMDiff.subtypeVal_comp_iff (diskOrdinaryCenterOpen ψ R) _).mp
  have hw : ContMDiff ordinaryModel ordinaryModel ∞
      (fun w:StandardDiskManifold.interiorOpen=>R • (w:Plane)) :=
    ((scaleDiffeomorph R hR).contMDiff).comp contMDiff_subtype_val
  exact hCore.2.2.2.2.1.comp_contMDiff hw
    (diskOrdinaryCenter_coordinate_target f p idx ψ r R hCore hR hRr)

omit [T2Space S] in
theorem diskOrdinaryCenterInverse_contMDiff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) :
    ContMDiff ordinaryModel ordinaryModel ∞ (diskOrdinaryCenterInverse ψ R hR) := by
  apply (ContMDiff.subtypeVal_comp_iff StandardDiskManifold.interiorOpen _).mp
  exact (scaleDiffeomorph R hR).symm.contMDiff.comp
    (hCore.2.2.2.1.comp_contMDiff contMDiff_subtype_val (fun q=>q.property.1))

/-- Genuine ordinary coordinates at the center and every disk-interior point; never polar at zero. -/
def diskOrdinaryCenterDiffeomorph (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r) :
    Diffeomorph ordinaryModel ordinaryModel StandardDiskManifold.interiorOpen
      (DiskOrdinaryCenter ψ R) ∞ where
  toEquiv := ⟨diskOrdinaryCenterForward f p idx ψ r R hCore hR hRr,diskOrdinaryCenterInverse ψ R hR,
    diskOrdinaryCenterInverse_leftInverse f p idx ψ r R hCore hR hRr,
    diskOrdinaryCenterInverse_rightInverse f p idx ψ r R hCore hR hRr⟩
  contMDiff_toFun := diskOrdinaryCenterForward_contMDiff f p idx ψ r R hCore hR hRr
  contMDiff_invFun := diskOrdinaryCenterInverse_contMDiff f p idx ψ r R hCore hR

@[simp] theorem diskOrdinaryCenterForward_disk_interior (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0<R) (hRr : R≤r)
    (w : StandardDiskManifold.interiorOpen) :
    (diskOrdinaryCenterForward f p idx ψ r R hCore hR hRr w).val=
      diskMapInterior ψ R (StandardDiskManifold.interiorInclusion w) := rfl


/-- Retained OLD points have an actual original-open zero germ everywhere, including offchart. -/
theorem trimmedOld_zero_germ (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S:=S))
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) (q : TrimmedOld f p ψ ε) :
    (M:S→ℝ)=ᶠ[𝓝 (trimVal f p ψ ε q)] (fun _=>0) := by
  by_cases hU : trimVal f p ψ ε q∈Uψ ψ
  · obtain ⟨x,hx,he⟩ := hU
    have hn : ¬|ψ x 0|<tau ε := by
      intro hh
      apply q.property
      refine ⟨ψ x,⟨ψ.map_source hx,hh⟩,?_⟩
      change (ψ.symm (ψ x):S)=trimVal f p ψ ε q
      rw [ψ.left_inv hx]
      exact he
    have hlarge : tau ε≤|ψ x 0| := le_of_not_gt hn
    have hs : tau ε^2≤(ψ x 0)^2 := by
      have hh := (sq_le_sq₀ (tau_pos ε hSigned.2.1).le (abs_nonneg (ψ x 0))).mpr hlarge
      simpa only [sq_abs] using hh
    have ht : 9*ε/4<(ψ x 0)^2 := by
      rw [tau_sq ε hSigned.2.1] at hs
      have hε:=hSigned.2.1
      linarith
    apply originalTailPatch_zero_germ f p ψ ε r hSigned M Φ hMod
    exact ⟨x,⟨hx,ht⟩,he⟩
  · apply notMem_tsupport_iff_eventuallyEq.mp
    intro ht
    obtain ⟨w,⟨hw,_⟩,he⟩ := hMod.2.1 ht
    apply hU
    exact ⟨ψ.symm w,ψ.map_target hw,he⟩

/-- Actual compact native boundary-face maps include BOTH closed endpoints. -/
def saddleFaceToOld (f : Scalar (S:=S))
    (_hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (y : J) : Old f p ε :=
  endToOld f p ψ ε r hSigned i
    (⟨0,by have hw:=endWidth_pos ε hSigned.2.1; change -endWidth ε<0 ∧ 0<endWidth ε; constructor <;> linarith⟩,y)

theorem saddleFaceToOld_contMDiff (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    letI := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
    ContMDiff (𝓡∂ 1) boundaryModel ∞ (saddleFaceToOld f hBoundary p ψ ε r hSigned i) := by
  let := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
  exact (endToOld_contMDiff f hBoundary p ψ ε r hSigned i).comp
    (contMDiff_const.prodMk contMDiff_id)

theorem saddleFaceToOld_value (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (y : J) :
    (saddleFaceToOld f hBoundary p ψ ε r hSigned i y:S)=bandMap ψ ε (face i,y) := by
  let h0 : EndTime ε := ⟨0,by
    have hw:=endWidth_pos ε hSigned.2.1
    change -endWidth ε<0 ∧ 0<endWidth ε
    constructor <;> linarith⟩
  have he : endCoord ε i (h0,y)=bandCoord ε (face i,y) := by
    rw [endCoord_profile ε hSigned.2.1 i (h0,y)]
    simp [h0,stripAmbient,bandCoord,face,mul_comm]
  change (ψ.symm (endCoord ε i (h0,y)):S)=(ψ.symm (bandCoord ε (face i,y)):S)
  exact congrArg (fun w:Plane=>(ψ.symm w:S)) he


/-- Native smooth lifting into the unchanged ACTUAL D2, generated from its genuine immersion. -/
theorem nativeDisk_contMDiff_of_ambient
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] (Isrc : ModelWithCorners ℝ E H)
    {N : Type z} [TopologicalSpace N] [ChartedSpace H N]
    (k : N→StandardDiskManifold.Disk) (hk : Continuous k)
    (hAmbient : ContMDiff Isrc ordinaryModel ∞ (fun q:N=>(k q:Plane))) :
    ContMDiff Isrc boundaryModel ∞ k := by
  have hImm := StandardDiskImmersion.global_restriction_isImmersion
    KnotHolonomy.Family.StandardUnknotDisk.standardDiskMap
    KnotHolonomy.Family.StandardUnknotDisk.standardDiskMap_smooth
    (fun d => KnotHolonomy.Family.StandardUnknotDisk.standardDiskMap_regular (StandardDiskAmbientSmooth.inclusion d))
  apply (ContMDiff.iff_comp_isImmersion hImm).mpr
  refine ⟨hk,?_⟩
  exact KnotHolonomy.Family.StandardUnknotDisk.standardDiskMap_smooth.contMDiff.comp hAmbient

/-- The genuine WHOLE birth disk is an open component of SAME G, using the original chart ball. -/
def birthComponentOpen (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) : TopologicalSpace.Opens (Rounded f M p ε) :=
  ⟨(sublevelToInterior (roundedScalar f M) (rounded_boundary f M p 0 ψ ε r Φ hMod hBoundary)
      (f (p:S)-ε) (signed_chart_lower_regular f p 0 ψ ε r hSigned).1) ⁻¹'
      (ψ.source∩ψ ⁻¹' Metric.ball 0 r),by
    exact (ψ.isOpen_inter_preimage Metric.isOpen_ball).preimage
      (sublevelToInterior_continuous (roundedScalar f M)
        (rounded_boundary f M p 0 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
        (signed_chart_lower_regular f p 0 ψ ε r hSigned).1)⟩
abbrev BirthComponent (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) :=
  birthComponentOpen f M hBoundary p ψ ε r hSigned Φ hMod

def birthComponentInterior (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ)
    (q : BirthComponent f M hBoundary p ψ ε r hSigned Φ hMod) : SurfaceInterior S :=
  sublevelToInterior (roundedScalar f M)
    (rounded_boundary f M p 0 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
    (signed_chart_lower_regular f p 0 ψ ε r hSigned).1 q.val

theorem birthComponent_coordinate_norm_bound (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ)
    (q : BirthComponent f M hBoundary p ψ ε r hSigned Φ hMod) :
    ‖ψ (birthComponentInterior f M hBoundary p ψ ε r hSigned Φ hMod q)‖≤Real.sqrt (2*ε) := by
  let x := birthComponentInterior f M hBoundary p ψ ε r hSigned Φ hMod q
  have hx : x∈ψ.source := q.property.1
  have hn : ‖ψ x‖<r := by
    simpa only [x,birthComponentInterior,Set.mem_preimage,Metric.mem_ball,dist_zero_right] using q.property.2
  have hr := hSigned.1.2.2.2.2.2.2.2.1
  have hχ : ‖ψ x‖^2/r^2≤1 := (div_le_one (sq_pos_of_pos hr)).mpr
    ((sq_le_sq₀ (norm_nonneg _) hr.le).mpr hn.le)
  have hf := hSigned.1.2.2.2.2.2.2.1 x hx
  have hm := hMod.2.2.2.1 x hx
  have hg : f (x:S)-M (x:S)≤f (p:S)-ε := q.val.property
  have hQ : Q 0 (ψ x)=‖ψ x‖^2 := by rw [plane_norm_squared]; simp only [Q,Fin.val_zero,ite_true]
  rw [hf,hm,hQ] at hg
  simp only [modelBump,Fin.val_zero,show (0:ℕ)≠1 by norm_num,ite_false,χ_one hχ,mul_one] at hg
  have hε:=hSigned.2.1
  have hs:=Real.sq_sqrt (show 0≤2*ε by positivity)
  change ‖ψ x‖≤Real.sqrt (2*ε)
  nlinarith [norm_nonneg (ψ x),Real.sqrt_nonneg (2*ε)]

def birthComponentInverse (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ)
    (q : BirthComponent f M hBoundary p ψ ε r hSigned Φ hMod) : StandardDiskManifold.Disk :=
  ⟨(Real.sqrt (2*ε))⁻¹ • ψ (birthComponentInterior f M hBoundary p ψ ε r hSigned Φ hMod q),by
    rw [KnotHolonomy.Dots.SharedGeometry.closedD2,Metric.mem_closedBall,dist_zero_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (signed_disk_radii f p 0 ψ ε r hSigned).1)]
    have hh:=mul_le_mul_of_nonneg_left
      (birthComponent_coordinate_norm_bound f M hBoundary p ψ ε r hSigned Φ hMod q)
      (inv_nonneg.mpr (signed_disk_radii f p 0 ψ ε r hSigned).1.le)
    simpa only [inv_mul_cancel₀ (signed_disk_radii f p 0 ψ ε r hSigned).1.ne'] using hh⟩

theorem birthDiskToRounded_mem_component (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) (d : StandardDiskManifold.Disk) :
    birthDiskToRounded f M p ψ ε r hSigned Φ hMod d∈
      birthComponentOpen f M hBoundary p ψ ε r hSigned Φ hMod := by
  have hr:=signed_disk_radii f p 0 ψ ε r hSigned
  have ht:=scaledDiskCoord_target f p 0 ψ r (Real.sqrt (2*ε)) hSigned.1 hr.1 hr.2.1.le d
  have he : sublevelToInterior (roundedScalar f M)
      (rounded_boundary f M p 0 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
      (signed_chart_lower_regular f p 0 ψ ε r hSigned).1
      (birthDiskToRounded f M p ψ ε r hSigned Φ hMod d)=
      ψ.symm (scaledDiskCoord (Real.sqrt (2*ε)) d) := by apply Subtype.ext; rfl
  change _∈ψ.source∩ψ ⁻¹' Metric.ball 0 r
  rw [he]
  refine ⟨ψ.map_target ht,?_⟩
  change ψ (ψ.symm (scaledDiskCoord (Real.sqrt (2*ε)) d))∈Metric.ball 0 r
  rw [ψ.right_inv ht,Metric.mem_ball,dist_zero_right,scaledDiskCoord,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr.1]
  have hd:=StandardDiskManifold.disk_norm_le_one d
  nlinarith

def birthComponentForward (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) :
    StandardDiskManifold.Disk→BirthComponent f M hBoundary p ψ ε r hSigned Φ hMod := fun d =>
  ⟨birthDiskToRounded f M p ψ ε r hSigned Φ hMod d,
    birthDiskToRounded_mem_component f M hBoundary p ψ ε r hSigned Φ hMod d⟩

theorem birthComponentInverse_leftInverse (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) :
    LeftInverse (birthComponentInverse f M hBoundary p ψ ε r hSigned Φ hMod)
      (birthComponentForward f M hBoundary p ψ ε r hSigned Φ hMod) := by
  intro d
  have hr:=signed_disk_radii f p 0 ψ ε r hSigned
  have ht:=scaledDiskCoord_target f p 0 ψ r (Real.sqrt (2*ε)) hSigned.1 hr.1 hr.2.1.le d
  apply Subtype.ext
  change (Real.sqrt (2*ε))⁻¹ • ψ (ψ.symm (Real.sqrt (2*ε) • (d:Plane)))=(d:Plane)
  change Real.sqrt (2*ε) • (d:Plane)∈ψ.target at ht
  rw [ψ.right_inv ht,smul_smul,inv_mul_cancel₀ hr.1.ne',one_smul]

theorem birthComponentInverse_rightInverse (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) :
    RightInverse (birthComponentInverse f M hBoundary p ψ ε r hSigned Φ hMod)
      (birthComponentForward f M hBoundary p ψ ε r hSigned Φ hMod) := by
  intro q
  have hr:=signed_disk_radii f p 0 ψ ε r hSigned
  apply Subtype.ext
  apply Subtype.ext
  change (ψ.symm (Real.sqrt (2*ε) • ((Real.sqrt (2*ε))⁻¹ •
    ψ (birthComponentInterior f M hBoundary p ψ ε r hSigned Φ hMod q))):S)=q.val.val
  rw [smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul]
  have hx : birthComponentInterior f M hBoundary p ψ ε r hSigned Φ hMod q∈ψ.source := q.property.1
  rw [ψ.left_inv hx]
  rfl

theorem birthComponentInverse_contMDiff (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hBoundary p 0 ψ ε r hSigned M Φ hMod
    ContMDiff boundaryModel boundaryModel ∞
      (birthComponentInverse f M hBoundary p ψ ε r hSigned Φ hMod) := by
  let := nativeRoundedChartedSpace f hBoundary p 0 ψ ε r hSigned M Φ hMod
  have hi : ContMDiff boundaryModel ordinaryModel ∞
      (birthComponentInterior f M hBoundary p ψ ε r hSigned Φ hMod) :=
    (native_sublevel_inclusion_contMDiff (roundedScalar f M)
      (rounded_boundary f M p 0 ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
      (signed_chart_lower_regular f p 0 ψ ε r hSigned).1
      (rounded_lower_regular f M p 0 ψ ε r Φ hMod)).comp contMDiff_subtype_val
  have hRaw : ContMDiff boundaryModel ordinaryModel ∞
      (fun q:BirthComponent f M hBoundary p ψ ε r hSigned Φ hMod=>
        (birthComponentInverse f M hBoundary p ψ ε r hSigned Φ hMod q:Plane)) :=
    (scaleDiffeomorph (Real.sqrt (2*ε)) (signed_disk_radii f p 0 ψ ε r hSigned).1).symm.contMDiff.comp
      (hSigned.1.2.2.2.1.comp_contMDiff hi (fun q=>q.property.1))
  apply nativeDisk_contMDiff_of_ambient boundaryModel _ _ hRaw
  exact Continuous.subtype_mk hRaw.continuous _

def birthComponentDiffeomorph (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hBoundary p 0 ψ ε r hSigned M Φ hMod
    Diffeomorph boundaryModel boundaryModel StandardDiskManifold.Disk
      (BirthComponent f M hBoundary p ψ ε r hSigned Φ hMod) ∞ := by
  letI := nativeRoundedChartedSpace f hBoundary p 0 ψ ε r hSigned M Φ hMod
  refine {
    toEquiv := ⟨birthComponentForward f M hBoundary p ψ ε r hSigned Φ hMod,
      birthComponentInverse f M hBoundary p ψ ε r hSigned Φ hMod,
      birthComponentInverse_leftInverse f M hBoundary p ψ ε r hSigned Φ hMod,
      birthComponentInverse_rightInverse f M hBoundary p ψ ε r hSigned Φ hMod⟩
    contMDiff_toFun := ?_
    contMDiff_invFun := birthComponentInverse_contMDiff f M hBoundary p ψ ε r hSigned Φ hMod }
  exact (ContMDiff.subtypeVal_comp_iff (birthComponentOpen f M hBoundary p ψ ε r hSigned Φ hMod) _).mp
    (birthDiskToRounded_contMDiff f M hBoundary p ψ ε r hSigned Φ hMod)


/-- Named TARGET outputs: literal whole finite carriers, never desired input certificates. -/
def WholeCarrierFacts (f M : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) : Prop :=
  if idx.val=0 then
    {q:S | f q-M q≤f (p:S)-ε}={q:S | f q≤f (p:S)-ε}∪range (diskMap ψ (Real.sqrt (2*ε))) ∧
    Disjoint {q:S | f q≤f (p:S)-ε} (range (diskMap ψ (Real.sqrt (2*ε))))
  else if idx.val=1 then
    {q:S | f q-M q≤f (p:S)-ε}=range (trimVal f p ψ ε)∪range (bandMap ψ ε) ∧
    ∀ x y:J,bandMap ψ ε (x,y)∈range (trimVal f p ψ ε) ↔ x=face 0 ∨ x=face 1
  else
    {q:S | f q-M q≤f (p:S)-ε}={q:S | f q≤f (p:S)-ε}∪range (diskMap ψ (Real.sqrt ε)) ∧
    {q:S | f q≤f (p:S)-ε}∩range (diskMap ψ (Real.sqrt ε))=
      range (diskBoundaryMap ψ (Real.sqrt ε))

theorem actual_whole_carrier_facts (f M : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p idx ψ ε r M Φ) : WholeCarrierFacts f M p idx ψ ε := by
  fin_cases idx
  · simpa only [WholeCarrierFacts,Fin.val_zero,ite_true] using
      birth_whole_carrier f p ψ ε r hSigned M Φ hMod
  · simp only [WholeCarrierFacts,one_ne_zero,ite_false,ite_true]
    exact ⟨saddle_whole_carrier f p ψ ε r hSigned M Φ hMod,
      saddle_seam_iff f p ψ ε r hSigned⟩
  · simpa only [WholeCarrierFacts,Fin.val_two,show (2:ℕ)≠0 by norm_num,
      show (2:ℕ)≠1 by norm_num,ite_false] using cap_whole_carrier f p ψ ε r hSigned M Φ hMod

include surfaceT2 in
/-- The SAME raw C∞ scalar factory generates chart/scale/modification and all literal carrier outputs.
The actual chart and coarse radius are selected BEFORE the arbitrary requested upper scale. -/
theorem exists_actual_rounded_handle_seams (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hc : f (p:S)<1) (hFinite : (criticalLocus f).Finite) (hValues : InjOn f (criticalLocus f)) :
    ∃ (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ),
    SignedChartCore f p idx ψ r ∧ ∀ εUpper:ℝ,0<εUpper→
    ∃ (ε : ℝ) (M : Scalar (S:=S))
      (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
      (ha : f (p:S)-ε<1) (hRA : ∀ q:S,f q=f (p:S)-ε→¬IsCritical f q),
      ε<εUpper ∧ ∃ (_hSigned : SignedChart f p idx ψ ε r)
        (_hMod : Modification f p idx ψ ε r M Φ),
      EndpointCoverage f p idx ψ ε M ∧ EndpointMaps f hBoundary p idx ψ ε ha hRA ∧
      WholeCarrierFacts f M p idx ψ ε := by
  obtain ⟨idx,ψ,r,hCore,hFactory⟩ := exists_single_critical_modification f hBoundary p hp hc hFinite hValues
  refine ⟨idx,ψ,r,hCore,?_⟩
  intro εUpper hUpper
  obtain ⟨ε,M,Φ,ha,hRA,hε,hSigned,hMod,hCoverage,hMaps⟩ := hFactory εUpper hUpper
  exact ⟨ε,M,Φ,ha,hRA,hε,hSigned,hMod,hCoverage,hMaps,
    actual_whole_carrier_facts f M p idx ψ ε r hSigned Φ hMod⟩


local instance small_disk_time_fact : Fact ((0:ℝ)<1/8) := ⟨by norm_num⟩
abbrev SmallDiskTime := Icc (0:ℝ) (1/8)
abbrev smallDiskCollarModel := (𝓡 1).prod (𝓡∂ 1)

/-- The literal actual native radial disk collar; whole Circle and both time endpoints. -/
def smallDiskCollar (z : Circle×SmallDiskTime) : StandardDiskManifold.Disk :=
  ⟨(1-(z.2:ℝ)) • γ z.1,by
    rw [KnotHolonomy.Dots.SharedGeometry.closedD2,Metric.mem_closedBall,dist_zero_right,
      norm_smul,Real.norm_eq_abs,gamma_norm]
    have hl:=z.2.property.1
    have hr:=z.2.property.2
    rw [abs_of_nonneg (by linarith : 0≤1-(z.2:ℝ)),mul_one]
    linarith⟩

theorem smallDiskCollar_contMDiff :
    ContMDiff smallDiskCollarModel boundaryModel ∞ smallDiskCollar := by
  have ht : ContMDiff smallDiskCollarModel 𝓘(ℝ) ∞ (fun z:Circle×SmallDiskTime=>(z.2:ℝ)) :=
    (contMDiff_subtypeVal_Icc (x:=(0:ℝ)) (y:=1/8)).comp contMDiff_snd
  have ha : ContMDiff smallDiskCollarModel ordinaryModel ∞
      (fun z:Circle×SmallDiskTime=>(smallDiskCollar z:Plane)) :=
    ((contMDiff_const (c:=(1:ℝ))).sub ht).smul
      (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp contMDiff_fst)
  exact nativeDisk_contMDiff_of_ambient smallDiskCollarModel smallDiskCollar
    (Continuous.subtype_mk ha.continuous _) ha

def smallDiskBirthTime (s : SmallDiskTime) : BirthTime :=
  ⟨(s:ℝ),by
    change -(1/4:ℝ)<(s:ℝ) ∧ (s:ℝ)<1/4
    have hl:=s.property.1
    have hr:=s.property.2
    constructor <;> linarith⟩

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
theorem birthAnnularMap_smallDiskCollar (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε : ℝ) (z : Circle×SmallDiskTime) :
    birthAnnularMap ψ ε (z.1,smallDiskBirthTime z.2)=
      diskMap ψ (Real.sqrt (2*ε)) (smallDiskCollar z) := by
  change (ψ.symm ((Real.sqrt (2*ε)*(1-(z.2:ℝ))) • γ z.1):S)=
    (ψ.symm (Real.sqrt (2*ε) • ((1-(z.2:ℝ)) • γ z.1)):S)
  rw [smul_smul]

/-- Actual cap normal conversion on the WHOLE closed small disk collar. -/
def capDiskCollarNormal (ε s : ℝ) : ℝ := -ε*(2*s-s^2)

theorem capDiskCollarNormal_hasDerivAt (ε s : ℝ) :
    HasDerivAt (capDiskCollarNormal ε) (-2*ε+2*ε*s) s := by
  convert ((hasDerivAt_const s (-ε)).mul
    (((hasDerivAt_id s).const_mul 2).sub ((hasDerivAt_id s).pow 2))) using 1 <;>
    try funext x
  all_goals simp only [capDiskCollarNormal,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,id_eq] <;> ring

def smallDiskCapTime (ε : ℝ) (hε : 0<ε) (s : SmallDiskTime) : CTime ε :=
  ⟨capDiskCollarNormal ε (s:ℝ),by
    have hl:=s.property.1
    have hr:=s.property.2
    have hpoly : -(1/2:ℝ)<(s:ℝ)^2-2*(s:ℝ) ∧ (s:ℝ)^2-2*(s:ℝ)≤0 := by
      constructor <;> nlinarith
    have hh:=mul_lt_mul_of_pos_left hpoly.1 hε
    have hu:=mul_nonpos_of_nonneg_of_nonpos hε.le hpoly.2
    change -ε/2<capDiskCollarNormal ε (s:ℝ) ∧ capDiskCollarNormal ε (s:ℝ)<ε/2
    unfold capDiskCollarNormal
    constructor <;> nlinarith⟩

theorem capAnnularCoord_smallDiskCollar (ε : ℝ) (hε : 0<ε) (z : Circle×SmallDiskTime) :
    capAnnularCoord ε (z.1,smallDiskCapTime ε hε z.2)=
      scaledDiskCoord (Real.sqrt ε) (smallDiskCollar z) := by
  have hs:=z.2.property.2
  have hR:=Real.sqrt_pos.mpr hε
  have ht:=capAnnularCoord_positive ε hε (z.1,smallDiskCapTime ε hε z.2)
  have he : Real.sqrt (ε+capDiskCollarNormal ε (z.2:ℝ))=
      Real.sqrt ε*(1-(z.2:ℝ)) := by
    have ht' : 0<ε+capDiskCollarNormal ε (z.2:ℝ) := ht
    have hsq:=Real.sq_sqrt ht'.le
    have hεsq:=Real.sq_sqrt hε.le
    have hnonneg : 0<Real.sqrt ε*(1-(z.2:ℝ)) := mul_pos hR (by linarith)
    have hcalc : (Real.sqrt ε*(1-(z.2:ℝ)))^2=ε+capDiskCollarNormal ε (z.2:ℝ) := by
      rw [mul_pow,hεsq]
      unfold capDiskCollarNormal
      ring
    nlinarith [Real.sqrt_nonneg (ε+capDiskCollarNormal ε (z.2:ℝ))]
  change Real.sqrt (ε+capDiskCollarNormal ε (z.2:ℝ)) • γ z.1=
    Real.sqrt ε • ((1-(z.2:ℝ)) • γ z.1)
  rw [he,smul_smul]

theorem capAnnularToRounded_smallDiskCollar (f M : Scalar (S:=S))
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) (z : Circle×SmallDiskTime) :
    capAnnularToRounded f M p ψ ε r hSigned Φ hMod (z.1,smallDiskCapTime ε hSigned.2.1 z.2)=
      capDiskToRounded f M p ψ ε r hSigned Φ hMod (smallDiskCollar z) := by
  apply Subtype.ext
  change (ψ.symm (capAnnularCoord ε (z.1,smallDiskCapTime ε hSigned.2.1 z.2)):S)=
    (ψ.symm (scaledDiskCoord (Real.sqrt ε) (smallDiskCollar z)):S)
  rw [capAnnularCoord_smallDiskCollar ε hSigned.2.1]

/-- Exact actual inward-normal conversion at the cap boundary, strictly opposite the old h-normal. -/
theorem capDiskCollarNormal_boundary_derivative (ε : ℝ) (hε : 0<ε) :
    HasDerivAt (capDiskCollarNormal ε) (-2*ε) 0 ∧ -2*ε<0 :=
  ⟨by simpa using capDiskCollarNormal_hasDerivAt ε 0,by linarith⟩


@[simp] theorem sigma_abs (i : Fin 2) : |σ i|=1 := by fin_cases i <;> norm_num [σ]

theorem endMap_clipped_iff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : EndTime ε×J) :
    endMap ψ ε i z∈clippedSlab ψ ε ↔ (z.1:ℝ)<0 := by
  have ht:=endCoord_target f p ψ ε r hSigned i z
  have hpos : 0<tau ε+(z.1:ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) (end_time_bounds ε hSigned.2.1 z.1).1
  have hu : |endCoord ε i z 0|=tau ε+(z.1:ℝ) := by
    simp only [endCoord,pair_zero,abs_mul,sigma_abs,one_mul,abs_of_pos hpos]
  constructor
  · rintro ⟨w,⟨hw,hWU⟩,he⟩
    have hi : ψ.symm w=ψ.symm (endCoord ε i z) := Subtype.ext he
    have hc:=congrArg ψ hi
    rw [ψ.right_inv hw,ψ.right_inv ht] at hc
    rw [hc] at hWU
    change |endCoord ε i z 0|<tau ε at hWU
    rw [hu] at hWU
    linarith
  · intro hh
    refine ⟨endCoord ε i z,⟨ht,?_⟩,rfl⟩
    change |endCoord ε i z 0|<tau ε
    rw [hu]
    linarith

/-- The actual retained OLD end side is h≥0 on ALL closed transverse J. -/
theorem endMap_trim_iff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : EndTime ε×J) :
    endMap ψ ε i z∈range (trimVal f p ψ ε) ↔ 0≤(z.1:ℝ) := by
  have hOld : f (endMap ψ ε i z)≤f (p:S)-ε :=
    (endToOld f p ψ ε r hSigned i z).property
  rw [mem_trim_range,endMap_clipped_iff f p ψ ε r hSigned i z]
  simp only [hOld,true_and,not_lt]

/-- The actual compact-band end side is h≤0 on ALL closed transverse J. -/
theorem endMap_band_iff (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : EndTime ε×J) :
    endMap ψ ε i z∈range (bandMap ψ ε) ↔ (z.1:ℝ)≤0 := by
  have hε:=hSigned.2.1
  have ht:=endCoord_target f p ψ ε r hSigned i z
  have hpos : 0<tau ε+(z.1:ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) (end_time_bounds ε hε z.1).1
  have hu : |endCoord ε i z 0|=tau ε+(z.1:ℝ) := by
    simp only [endCoord,pair_zero,abs_mul,sigma_abs,one_mul,abs_of_pos hpos]
  rw [bandMap_range f p 1 ψ ε r hSigned]
  constructor
  · rintro ⟨w,⟨hw,hU,hV⟩,he⟩
    have hi : ψ.symm w=ψ.symm (endCoord ε i z) := Subtype.ext he
    have hc:=congrArg ψ hi
    rw [ψ.right_inv hw,ψ.right_inv ht] at hc
    rw [hc,hu] at hU
    linarith
  · intro hh
    refine ⟨endCoord ε i z,⟨ht,?_,?_⟩,rfl⟩
    · rw [hu]
      linarith
    · have hB := profile_tail ε hε (endCoord ε i z 0) (endCoord_tail ε hε i z).le
      have hN : 0≤(tau ε+(z.1:ℝ))^2-ε := by
        have hT:=endCoord_tail ε hε i z
        simp only [endCoord,pair_zero,mul_pow,sigma_squared,one_mul] at hT
        linarith
      have hY:=interval_sq_le_one z.2
      have hm:=mul_le_mul_of_nonneg_right hY hN
      rw [hB]
      simp only [endCoord,pair_zero,pair_one,mul_pow,sigma_squared,one_mul,Real.sq_sqrt hN]
      simpa only [one_mul] using hm

/-- The WHOLE two-sided native old end tube is covered by the two literal retained pieces.
Neither one alone is falsely assigned the final native handle atlas at their corner. -/
theorem endMap_whole_retained_union (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : EndTime ε×J) :
    endMap ψ ε i z∈range (trimVal f p ψ ε)∪range (bandMap ψ ε) := by
  rw [Set.mem_union,endMap_trim_iff f p ψ ε r hSigned i z,endMap_band_iff f p ψ ε r hSigned i z]
  exact le_total 0 (z.1:ℝ)


omit [T2Space S] in
/-- Generated native OLD manifold instance on the SAME original subtype topology. -/
theorem nativeOld_isManifold (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    letI := nativeOldChartedSpace f hBoundary p idx ψ ε r hSigned
    IsManifold boundaryModel ∞ (Old f p ε) := by
  let := nativeOldChartedSpace f hBoundary p idx ψ ε r hSigned
  exact native_sublevel_isManifold f hBoundary (f (p:S)-ε)
    (signed_chart_lower_regular f p idx ψ ε r hSigned).1
    (signed_chart_lower_regular f p idx ψ ε r hSigned).2

/-- Generated native rounded manifold instance, never an atlas/manifold input. -/
theorem nativeRounded_isManifold (f M : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r)
    (Φ : Time→OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p idx ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hBoundary p idx ψ ε r hSigned M Φ hMod
    IsManifold boundaryModel ∞ (Rounded f M p ε) := by
  let := nativeRoundedChartedSpace f hBoundary p idx ψ ε r hSigned M Φ hMod
  exact native_sublevel_isManifold (roundedScalar f M)
    (rounded_boundary f M p idx ψ ε r Φ hMod hBoundary) (f (p:S)-ε)
    (signed_chart_lower_regular f p idx ψ ε r hSigned).1
    (rounded_lower_regular f M p idx ψ ε r Φ hMod)

/-- The actual compact source has its WHOLE continuous physical band image compact. -/
theorem bandMap_whole_image_compact (f : Scalar (S:=S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : IsCompact (range (bandMap ψ ε)) := by
  simpa only [Set.image_univ] using
    (isCompact_univ : IsCompact (univ : Set Rect)).image (bandMap_contMDiff f p idx ψ ε r hSigned).continuous

theorem correctedMap_whole_image_compact (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) : IsCompact (range (correctedMap ψ ε)) := by
  simpa only [Set.image_univ] using
    (isCompact_univ : IsCompact (univ : Set Rect)).image (correctedMap_contMDiff f p ψ ε r hSigned).continuous

include surfaceT2 in
/-- Genuine proper closed face embedding into generated native OLD, ALL J endpoints included. -/
theorem saddleFaceToOld_isEmbedding (f : Scalar (S:=S))
    (hBoundary : ∀ q:S,boundaryModel.IsBoundaryPoint q→f q=1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    Topology.IsEmbedding (saddleFaceToOld f hBoundary p ψ ε r hSigned i) := by
  let := nativeOldChartedSpace f hBoundary p 1 ψ ε r hSigned
  have hi : Injective (saddleFaceToOld f hBoundary p ψ ε r hSigned i) := by
    intro x y he
    have hp:=congrArg (fun q:Old f p ε=>(q:S)) he
    rw [saddleFaceToOld_value f hBoundary p ψ ε r hSigned i x,
      saddleFaceToOld_value f hBoundary p ψ ε r hSigned i y] at hp
    exact congrArg Prod.snd (bandMap_injective f p 1 ψ ε r hSigned hp)
  exact ((saddleFaceToOld_contMDiff f hBoundary p ψ ε r hSigned i).continuous.isClosedEmbedding hi).isEmbedding

/-- The two WHOLE closed attaching arcs are physically disjoint. -/
theorem saddle_closed_faces_disjoint (f : Scalar (S:=S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    Disjoint (range (fun y:J=>bandMap ψ ε (face 0,y)))
      (range (fun y:J=>bandMap ψ ε (face 1,y))) := by
  apply Set.disjoint_left.mpr
  intro q hq0 hq1
  obtain ⟨y0,he0⟩:=hq0
  obtain ⟨y1,he1⟩:=hq1
  have he:=bandMap_injective f p 1 ψ ε r hSigned (he0.trans he1.symm)
  have hx:=congrArg (fun z:Rect=>(z.1:ℝ)) he
  norm_num [face,σ] at hx


end NativeDiskPieces

end OriginalCarrier
end KnotHolonomy.Geometry.SurfaceRoundedHandleSeams
