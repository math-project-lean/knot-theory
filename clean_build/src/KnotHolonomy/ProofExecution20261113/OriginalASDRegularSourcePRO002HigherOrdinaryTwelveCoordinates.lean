import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology ContDiff BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates

abbrev E4 := Model 4
abbrev Colors := Module.finrank ℝ ASDAdjoint.AdjointModel
abbrev FullRead (p : ℕ) := EuclideanSpace ℝ (TensorHSReadout.Index 4 Colors p)
abbrev Twelve := EuclideanSpace ℝ (Fin 3 × Fin 4)

def oneIndex (hcolor : Colors = 3) : TensorHSReadout.Index 4 Colors 1 ≃ Fin 3 × Fin 4 where
  toFun r := (Fin.cast hcolor r.2,r.1 0)
  invFun r := (fun _ => r.2,Fin.cast hcolor.symm r.1)
  left_inv := by
    rintro ⟨v,c⟩
    apply Prod.ext
    · funext i
      exact congrArg v (Subsingleton.elim 0 i)
    · apply Fin.ext
      rfl
  right_inv := by
    rintro ⟨c,i⟩
    apply Prod.ext
    · apply Fin.ext
      rfl
    · rfl

/-- This is only the literal permutation of the same four tangent slots and
three original adjoint colors. -/
def oneReadTwelve (hcolor : Colors = 3) : FullRead 1 ≃ₗᵢ[ℝ] Twelve :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (oneIndex hcolor)

theorem oneReadTwelve_value (hcolor : Colors = 3) (u : FullRead 1) (r : Fin 3 × Fin 4) :
    oneReadTwelve hcolor u r = u ((fun _ => r.2),Fin.cast hcolor.symm r.1) := rfl

/-- The scalar column of the actual twelve target rows. -/
def scalarReadTwelve (hcolor : Colors = 3) : FullRead 0 →L[ℝ] Twelve :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
        Fin.cases (u (Fin.elim0,Fin.cast hcolor.symm r.1)) (fun _ => 0) r.2)
      map_add' := by
        intro u v
        apply PiLp.ext
        rintro ⟨c,i⟩
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [PiLp.add_apply]
      map_smul' := by
        intro t u
        apply PiLp.ext
        rintro ⟨c,i⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simp }

/-- Literal values of the original three self-dual pair columns. -/
def twoReadTwelveValues (hcolor : Colors = 3) (u : FullRead 2) : Twelve :=
  WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
    Fin.cases 0 (fun j : Fin 3 =>
      2 * u (![ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) j),
        ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) j)],
          Fin.cast hcolor.symm r.1)) r.2)

/-- The three original self-dual pair columns, with their actual factor two. -/
def twoReadTwelve (hcolor : Colors = 3) : FullRead 2 →L[ℝ] Twelve :=
  LinearMap.toContinuousLinearMap
    { toFun := twoReadTwelveValues hcolor
      map_add' := by
        intro u v
        apply PiLp.ext
        rintro ⟨c,i⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [twoReadTwelveValues]
        · simp [twoReadTwelveValues,PiLp.add_apply,mul_add]
      map_smul' := by
        intro t u
        apply PiLp.ext
        rintro ⟨c,i⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [twoReadTwelveValues]
        · simp [twoReadTwelveValues,PiLp.smul_apply,smul_eq_mul,mul_left_comm] }

theorem scalarReadTwelve_value (hcolor : Colors = 3) (u : FullRead 0) (r : Fin 3 × Fin 4) :
    scalarReadTwelve hcolor u r =
      Fin.cases (u (Fin.elim0,Fin.cast hcolor.symm r.1)) (fun _ => 0) r.2 := rfl

theorem twoReadTwelve_value (hcolor : Colors = 3) (u : FullRead 2) (r : Fin 3 × Fin 4) :
    twoReadTwelve hcolor u r =
      Fin.cases 0 (fun j : Fin 3 =>
        2 * u (![ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) j),
          ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) j)],
            Fin.cast hcolor.symm r.1)) r.2 := rfl

/-- A fixed literal coordinate isometry preserves the actual compact-test weak
first derivatives. This supplies the twelve-coordinate version of the native
all-rank ordinary read without changing the underlying physical function. -/
theorem same_fixed_isometry_preserves_the_actual_four_weak_derivatives
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : F ≃ₗᵢ[ℝ] H) (O : Set E4)
    (u : Lp F 2 ((volume : Measure E4).restrict O))
    (du : Fin 4 → Lp F 2 ((volume : Measure E4).restrict O))
    (hWeak : ∀ (i : Fin 4) (v : E4 → F), ContDiff ℝ ∞ v →
      HasCompactSupport v → tsupport v ⊆ O →
      (∫ z : E4, inner ℝ (du i z) (v z) ∂(volume.restrict O)) =
        -(∫ z : E4, inner ℝ (u z)
          (fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))) ∂(volume.restrict O))) :
    ∀ (i : Fin 4) (v : E4 → H), ContDiff ℝ ∞ v →
      HasCompactSupport v → tsupport v ⊆ O →
      (∫ z : E4, inner ℝ (e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2
        (volume.restrict O) (du i) z) (v z) ∂(volume.restrict O)) =
      -(∫ z : E4, inner ℝ (e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2
        (volume.restrict O) u z)
          (fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))) ∂(volume.restrict O)) := by
  intro i v hv hc hs
  let A := e.toContinuousLinearEquiv.toContinuousLinearMap
  let B := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let w := B ∘ v
  have hw : ContDiff ℝ ∞ w := B.contDiff.comp hv
  have hwc : HasCompactSupport w := hc.comp_left (map_zero B)
  have hws : tsupport w ⊆ O := (tsupport_comp_subset (map_zero B) v).trans hs
  have hInner (x : F) (y : H) : inner ℝ (A x) y = inner ℝ x (B y) := by
    change inner ℝ (e x) y = inner ℝ x (e.symm y)
    have h := e.inner_map_map x (e.symm y)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h
  have hd (z : E4) : fderiv ℝ w z (EuclideanSpace.single i (1 : ℝ)) =
      B (fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))) := by
    exact congrArg (fun L => L (EuclideanSpace.single i (1 : ℝ)))
      ((B.hasFDerivAt.comp z ((hv.differentiable (by simp) z).hasFDerivAt)).fderiv)
  change (∫ z : E4, inner ℝ (A.compLpL 2 (volume.restrict O) (du i) z) (v z)
    ∂(volume.restrict O)) =
    -(∫ z : E4, inner ℝ (A.compLpL 2 (volume.restrict O) u z)
      (fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))) ∂(volume.restrict O))
  calc
    _ = ∫ z : E4, inner ℝ (du i z) (w z) ∂(volume.restrict O) := by
      apply integral_congr_ae
      filter_upwards [A.coeFn_compLpL (du i)] with z hz
      rw [hz,hInner]
      rfl
    _ = -(∫ z : E4, inner ℝ (u z)
        (fderiv ℝ w z (EuclideanSpace.single i (1 : ℝ))) ∂(volume.restrict O)) :=
      hWeak i w hw hwc hws
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [A.coeFn_compLpL u] with z hz
      rw [hz,hInner,hd]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
