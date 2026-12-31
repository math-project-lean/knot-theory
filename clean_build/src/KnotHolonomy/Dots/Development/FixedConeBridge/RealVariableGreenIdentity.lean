import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableTransposeCoefficients

/-!
# Formal Green identity for the actual real variable Schwartz operator

Both sides use the unchanged physical coefficient pairing and actual Lebesgue
volume. Integration by parts is supplied by the proved Schwartz bilinear
identity. The full variable principal and coefficient derivative terms remain
present, as does the genuine L2 output used by the approximation theorem.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Function Filter Topology MeasureTheory
open scoped SchwartzMap LineDeriv InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

/-- The genuine L2 pairing of Schwartz functions is its literal pointwise integral. -/
theorem realSchwartzToLp_inner (f g : 𝓢(Spatial, RealForm)) :
    ⟪f.toLp 2 volume,g.toLp 2 volume⟫_ℝ =
      ∫ x : Spatial, ⟪f x,g x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume,g.coeFn_toLp 2 volume] with x hf hg
  rw [hf,hg]

/-- Actual integration by parts in the two original L2 classes. -/
theorem realSchwartzToLp_derivative (f g : 𝓢(Spatial, RealForm)) (v : Spatial) :
    ⟪f.toLp 2 volume,(∂_{v} g : 𝓢(Spatial, RealForm)).toLp 2 volume⟫_ℝ =
      -⟪(∂_{v} f : 𝓢(Spatial, RealForm)).toLp 2 volume,g.toLp 2 volume⟫_ℝ := by
  rw [realSchwartzToLp_inner,realSchwartzToLp_inner]
  exact SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left f g (innerSL ℝ) v

/-- The actual constant physical adjoint in the genuine L2 pairing. -/
theorem realSchwartzToLp_postcomp_adjoint (T : RealForm →L[ℝ] RealForm)
    (f g : 𝓢(Spatial, RealForm)) :
    ⟪(SchwartzMap.postcompCLM T.adjoint f).toLp 2 volume,g.toLp 2 volume⟫_ℝ =
      ⟪f.toLp 2 volume,(SchwartzMap.postcompCLM T g).toLp 2 volume⟫_ℝ := by
  rw [realSchwartzToLp_inner,realSchwartzToLp_inner]
  apply integral_congr_ae
  filter_upwards [] with x
  exact T.adjoint_inner_left (g x) (f x)

/-- The actual varying real adjoint in the genuine L2 pairing. -/
theorem realSchwartzToLp_matrix_adjoint
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (f g : 𝓢(Spatial, RealForm)) :
    ⟪(realMatrixSchwartzProduct (realSchwartzAdjoint a) f).toLp 2 volume,
      g.toLp 2 volume⟫_ℝ =
      ⟪f.toLp 2 volume,(realMatrixSchwartzProduct a g).toLp 2 volume⟫_ℝ := by
  rw [realSchwartzToLp_inner,realSchwartzToLp_inner]
  apply integral_congr_ae
  filter_upwards [] with x
  exact (a x).adjoint_inner_left (g x) (f x)

private theorem realSchwartzPostcomp_derivative (T : RealForm →L[ℝ] RealForm)
    (f : 𝓢(Spatial, RealForm)) (v : Spatial) :
    SchwartzMap.postcompCLM T (∂_{v} f) = ∂_{v} (SchwartzMap.postcompCLM T f) := by
  apply SchwartzMap.ext
  intro x
  simp only [SchwartzMap.postcompCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : fderiv ℝ (SchwartzMap.postcompCLM T f) x = T.comp (fderiv ℝ f x) :=
    (T.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv
  rw [hd]
  rfl

/-- The full actual derivative of a varying coefficient product. -/
theorem realMatrixSchwartzProduct_derivative
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (f : 𝓢(Spatial, RealForm)) (v : Spatial) :
    ∂_{v} (realMatrixSchwartzProduct a f) =
      realMatrixSchwartzProduct a (∂_{v} f) + realMatrixSchwartzProduct (∂_{v} a) f := by
  apply SchwartzMap.ext
  intro x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,add_apply,realMatrixSchwartzProduct_apply]
  change fderiv ℝ (fun y => a y (f y)) x v = _
  rw [fderiv_clm_apply a.differentiableAt f.differentiableAt]
  rfl

private theorem realSchwartz_constant_green (T : RealForm →L[ℝ] RealForm)
    (phi f : 𝓢(Spatial, RealForm)) (v : Spatial) :
    -⟪(SchwartzMap.postcompCLM T.adjoint (∂_{v} phi)).toLp 2 volume,f.toLp 2 volume⟫_ℝ =
      ⟪phi.toLp 2 volume,(SchwartzMap.postcompCLM T (∂_{v} f)).toLp 2 volume⟫_ℝ := by
  have hi := realSchwartzToLp_derivative (SchwartzMap.postcompCLM T.adjoint phi) f v
  rw [← realSchwartzPostcomp_derivative] at hi
  exact hi.symm.trans (realSchwartzToLp_postcomp_adjoint T phi (∂_{v} f))

private theorem realSchwartz_variable_green
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (phi f : 𝓢(Spatial, RealForm)) (v : Spatial) :
    -(⟪(realMatrixSchwartzProduct (realSchwartzAdjoint a) (∂_{v} phi)).toLp 2 volume,
        f.toLp 2 volume⟫_ℝ +
      ⟪(realMatrixSchwartzProduct (realSchwartzAdjoint (∂_{v} a)) phi).toLp 2 volume,
        f.toLp 2 volume⟫_ℝ) =
      ⟪phi.toLp 2 volume,(realMatrixSchwartzProduct a (∂_{v} f)).toLp 2 volume⟫_ℝ := by
  let L := SchwartzMap.toLpCLM ℝ RealForm 2 (volume : Measure Spatial)
  have hd : (∂_{v} (realMatrixSchwartzProduct (realSchwartzAdjoint a) phi) :
      𝓢(Spatial, RealForm)).toLp 2 volume =
      (realMatrixSchwartzProduct (realSchwartzAdjoint a) (∂_{v} phi)).toLp 2 volume +
        (realMatrixSchwartzProduct (realSchwartzAdjoint (∂_{v} a)) phi).toLp 2 volume := by
    change L _ = L _ + L _
    rw [realMatrixSchwartzProduct_derivative,← realSchwartzAdjoint_derivative,map_add]
  have hi := realSchwartzToLp_derivative
    (realMatrixSchwartzProduct (realSchwartzAdjoint a) phi) f v
  rw [hd,inner_add_left] at hi
  exact hi.symm.trans (realSchwartzToLp_matrix_adjoint a phi (∂_{v} f))

/-- The displayed formal transpose is itself a genuine Schwartz field. -/
def realVariableFormalTransposeSchwartz
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (phi : 𝓢(Spatial, RealForm)) : 𝓢(Spatial, RealForm) :=
  -(∑ j : Fin 3, SchwartzMap.postcompCLM
      (clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)).adjoint
      (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} phi)) -
    (∑ j : Fin 3,
      (realMatrixSchwartzProduct (realSchwartzAdjoint (a j))
        (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} phi) +
      realMatrixSchwartzProduct
        (realSchwartzAdjoint (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} (a j))) phi)) +
    realMatrixSchwartzProduct (realSchwartzAdjoint b) phi

@[simp]
theorem realVariableFormalTransposeSchwartz_apply
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (phi : 𝓢(Spatial, RealForm)) (x : Spatial) :
    realVariableFormalTransposeSchwartz a b phi x =
      realVariableFormalTranspose a b phi x := by
  simp only [realVariableFormalTransposeSchwartz,realVariableFormalTranspose,
    add_apply,sub_apply,neg_apply,sum_apply,SchwartzMap.postcompCLM_apply,
    realMatrixSchwartzProduct_apply,realSchwartzAdjoint_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- Exact formal Green identity with the literal actual L2 variable output. -/
theorem realVariableFormalTranspose_green_L2
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (phi f : 𝓢(Spatial, RealForm)) :
    ⟪(realVariableFormalTransposeSchwartz a b phi).toLp 2 volume,f.toLp 2 volume⟫_ℝ =
      ⟪phi.toLp 2 volume,realVariableSchwartzOutput a b f⟫_ℝ := by
  let L := SchwartzMap.toLpCLM ℝ RealForm 2 (volume : Measure Spatial)
  let e : Fin 3 → Spatial := EuclideanSpace.basisFun (Fin 3) ℝ
  have hC (j : Fin 3) :
      -⟪L (SchwartzMap.postcompCLM (clifford (e j)).adjoint (∂_{e j} phi)),L f⟫_ℝ =
        ⟪L phi,L (SchwartzMap.postcompCLM (clifford (e j)) (∂_{e j} f))⟫_ℝ :=
    realSchwartz_constant_green (clifford (e j)) phi f (e j)
  have hA (j : Fin 3) :
      -(⟪L (realMatrixSchwartzProduct (realSchwartzAdjoint (a j)) (∂_{e j} phi)),L f⟫_ℝ +
        ⟪L (realMatrixSchwartzProduct (realSchwartzAdjoint (∂_{e j} (a j))) phi),L f⟫_ℝ) =
        ⟪L phi,L (realMatrixSchwartzProduct (a j) (∂_{e j} f))⟫_ℝ :=
    realSchwartz_variable_green (a j) phi f (e j)
  have hB : ⟪L (realMatrixSchwartzProduct (realSchwartzAdjoint b) phi),L f⟫_ℝ =
      ⟪L phi,L (realMatrixSchwartzProduct b f)⟫_ℝ := realSchwartzToLp_matrix_adjoint b phi f
  change ⟪L (realVariableFormalTransposeSchwartz a b phi),L f⟫_ℝ =
    ⟪L phi,L (spatialRealSchwartzDifferential f) +
      (∑ j : Fin 3, L (realMatrixSchwartzProduct (a j) (∂_{e j} f))) +
      L (realMatrixSchwartzProduct b f)⟫_ℝ
  simp only [realVariableFormalTransposeSchwartz,spatialRealSchwartzDifferential,
    map_add,map_sub,map_neg,map_sum,inner_add_left,inner_sub_left,inner_neg_left,
    sum_inner,inner_add_right,inner_sum]
  change -(∑ j : Fin 3,
      ⟪L (SchwartzMap.postcompCLM (clifford (e j)).adjoint (∂_{e j} phi)),L f⟫_ℝ) -
    (∑ j : Fin 3,
      (⟪L (realMatrixSchwartzProduct (realSchwartzAdjoint (a j)) (∂_{e j} phi)),L f⟫_ℝ +
        ⟪L (realMatrixSchwartzProduct (realSchwartzAdjoint (∂_{e j} (a j))) phi),L f⟫_ℝ)) +
    ⟪L (realMatrixSchwartzProduct (realSchwartzAdjoint b) phi),L f⟫_ℝ = _
  simp only [sub_eq_add_neg,← Finset.sum_neg_distrib,hC,hA,hB]
  rfl

/-- The actual formal-transpose pairing is integrable, with no additional hypothesis. -/
theorem realVariableFormalTranspose_pairing_integrable
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (phi f : 𝓢(Spatial, RealForm)) :
    Integrable (fun x : Spatial => ⟪realVariableFormalTranspose a b phi x,f x⟫_ℝ) := by
  have hi := (SchwartzMap.pairing (innerSL ℝ)
    (realVariableFormalTransposeSchwartz a b phi) f).integrable (μ := (volume : Measure Spatial))
  apply hi.congr
  filter_upwards [] with x
  change ⟪realVariableFormalTransposeSchwartz a b phi x,f x⟫_ℝ = _
  rw [realVariableFormalTransposeSchwartz_apply]

/-- The literal actual variable L2 output has an integrable Schwartz pairing. -/
theorem realVariableSchwartzOutput_pairing_integrable
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (phi f : 𝓢(Spatial, RealForm)) :
    Integrable (fun x : Spatial => ⟪phi x,realVariableSchwartzOutput a b f x⟫_ℝ) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (phi.toLp 2 volume)
    (realVariableSchwartzOutput a b f)).congr
  filter_upwards [phi.coeFn_toLp 2 volume] with x hx
  rw [hx]

/-- The full literal real formal Green identity in ordinary coordinate integrals. -/
theorem realVariableFormalTranspose_green_integral
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (phi f : 𝓢(Spatial, RealForm)) :
    (∫ x : Spatial, ⟪realVariableFormalTranspose a b phi x,f x⟫_ℝ) =
      ∫ x : Spatial, ⟪phi x,realVariableSchwartzOutput a b f x⟫_ℝ := by
  calc
    _ = ⟪(realVariableFormalTransposeSchwartz a b phi).toLp 2 volume,f.toLp 2 volume⟫_ℝ := by
      rw [realSchwartzToLp_inner]
      simp only [realVariableFormalTransposeSchwartz_apply]
    _ = ⟪phi.toLp 2 volume,realVariableSchwartzOutput a b f⟫_ℝ :=
      realVariableFormalTranspose_green_L2 a b phi f
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [phi.coeFn_toLp 2 volume] with x hx
      rw [hx]

/-- Every actual Schwartz graph pair satisfies the actual real weak equation. -/
theorem realVariableSchwartz_weak_pairing
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (f : 𝓢(Spatial, RealForm)) :
    RealVariableWeakPairing a b (f.toLp 2 volume) (realVariableSchwartzOutput a b f) := by
  intro phi
  calc
    _ = ∫ x : Spatial, ⟪realVariableFormalTranspose a b phi x,f x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [f.coeFn_toLp 2 volume] with x hx
      rw [hx]
    _ = _ := realVariableFormalTranspose_green_integral a b phi f

end KnotHolonomy.Dots.Development.FixedConeBridge
