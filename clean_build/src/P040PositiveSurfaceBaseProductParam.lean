import P040SigmaNormalBoxBaseClass

/-! The two independent original base parametrizations, at arbitrary
points and with their own positive radii, carry the literal positive mu8
to the positive ordinary product chart. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 6000
open Set Function Filter CategoryTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open DG01 DG01.RationalCap DG07 PD04

def baseProductPairLinear (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (V 2 × V 2) ≃L[ℝ] (V 2 × V 2) :=
  (baseScaleLinear r hr).prodCongr (baseScaleLinear s hs)

theorem baseProductPairLinear_det_pos (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    0 < (baseProductPairLinear r s hr hs).toContinuousLinearMap.det := by
  change 0 < LinearMap.det ((baseScaleLinear r hr).toLinearMap.prodMap
    (baseScaleLinear s hs).toLinearMap)
  rw [LinearMap.det_prodMap]
  apply mul_pos
  · change 0 < (baseScaleLinear r hr).toContinuousLinearMap.det
    rw [baseScaleLinear_coe]
    exact baseScaleDerivative_det_pos r hr
  · change 0 < (baseScaleLinear s hs).toContinuousLinearMap.det
    rw [baseScaleLinear_coe]
    exact baseScaleDerivative_det_pos s hs

def baseProductFourLinear (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : V 4 ≃L[ℝ] V 4 :=
  positiveProductCoordinates.symm.trans
    ((baseProductPairLinear r s hr hs).trans positiveProductCoordinates)

theorem baseProductFourLinear_det_pos (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    0 < (baseProductFourLinear r s hr hs).toContinuousLinearMap.det := by
  have h := LinearMap.det_conj (baseProductPairLinear r s hr hs).toLinearMap
    positiveProductCoordinates.toLinearEquiv
  have eq : (baseProductFourLinear r s hr hs).toContinuousLinearMap.det =
      (baseProductPairLinear r s hr hs).toContinuousLinearMap.det := h
  rw [eq]
  exact baseProductPairLinear_det_pos r s hr hs

theorem baseProductFourLinear_read (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (v : V 4) :
    baseProductFourLinear r s hr hs v = positiveProductCoordinates
      (r • blockProj false v,s • blockProj true v) := by
  change positiveProductCoordinates
    (baseScaleLinear r hr (blockProj false v),baseScaleLinear s hs (blockProj true v)) = _
  rw [baseScaleLinear_read,baseScaleLinear_read]

variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 2)) (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def baseProductMap (p q : Y) : C(V 4,Y × Y) :=
  ((normalBoxBaseMap Y e G p).comp (blockProj false)).prodMk
    ((normalBoxBaseMap Y e G q).comp (blockProj true))

theorem baseProduct_in_chart (p q : Y) (v : V 4) :
    baseProductMap Y e G p q v ∈ (boxProductChart Y e (p,q)).source := by
  refine ⟨⟨(e p).map_target ?_,(e q).map_target ?_⟩,trivial⟩
  · change normalCoordinate Y e p (G.radius p) (blockProj false v) ∈ (e p).target
    simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside p 1 (blockProj false v)
  · change normalCoordinate Y e q (G.radius q) (blockProj true v) ∈ (e q).target
    simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside q 1 (blockProj true v)

theorem baseProduct_avoids (p q : Y) :
    MapsTo (baseProductMap Y e G p q) ({(0:V 4)}ᶜ) ({(p,q)}ᶜ) := by
  intro v hv hpq
  have hleft : blockProj false v = 0 := by
    by_contra hn
    exact normalBoxBaseMap_off_zero Y e G p hn (congrArg Prod.fst hpq)
  have hright : blockProj true v = 0 := by
    by_contra hn
    exact normalBoxBaseMap_off_zero Y e G q hn (congrArg Prod.snd hpq)
  have h : positiveProductCoordinates.symm v = 0 := Prod.ext hleft hright
  exact hv (positiveProductCoordinates.symm.injective (h.trans (map_zero _).symm))

theorem baseProduct_coordinate_readback (p q : Y) (v : V 4)
    (hleft : clamped2 (blockProj false v) = blockProj false v)
    (hright : clamped2 (blockProj true v) = blockProj true v) :
    boxProductChart Y e (p,q) (baseProductMap Y e G p q v) - boxProductChart Y e (p,q) (p,q) =
      baseProductFourLinear (G.radius p) (G.radius q) (G.radius_pos p) (G.radius_pos q) v := by
  have hl : e p (normalBoxBaseMap Y e G p (blockProj false v)) =
      normalCoordinate Y e p (G.radius p) (blockProj false v) :=
    (e p).right_inv (by
      simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside p 1 (blockProj false v))
  have hr : e q (normalBoxBaseMap Y e G q (blockProj true v)) =
      normalCoordinate Y e q (G.radius q) (blockProj true v) :=
    (e q).right_inv (by
      simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside q 1 (blockProj true v))
  change positiveProductCoordinates
    (e p (normalBoxBaseMap Y e G p (blockProj false v)),
      e q (normalBoxBaseMap Y e G q (blockProj true v))) -
      positiveProductCoordinates (e p p,e q q) = _
  rw [hl,hr,baseProductFourLinear_read,←map_sub]
  congr 1
  apply Prod.ext <;> dsimp [normalCoordinate]
  · rw [hleft]
    abel
  · rw [hright]
    abel

/-- The exact original rational positive-eight class is preserved by
these independent base maps at every ordered point pair. -/
theorem baseProduct_original_positive4 (p q : Y) :
    P040DG11.Coefficient.supportMap coeff 4 ({(0:V 4)} : Set (V 4)) ({(p,q)} : Set (Y × Y))
      (baseProductMap Y e G p q) (baseProduct_avoids Y e G p q)
      ((integerToRationalRelativeH ({(0:V 4)}ᶜ) 4).hom literalFourClass) =
    PD05.primitivePointOrientation 4 literalFourClass
      (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,q) := by
  obtain ⟨U,ho,h0,hu⟩ := normalBox_coordinate_window
  apply P040DG11.positive_parametrization_rational 4 (by simp [V])
    (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,q)
    (baseProductMap Y e G p q) (baseProduct_avoids Y e G p q) U ho h0
    (fun v _ => baseProduct_in_chart Y e G p q v)
    (baseProductFourLinear (G.radius p) (G.radius q) (G.radius_pos p) (G.radius_pos q)) _
    (fun v hv => baseProduct_coordinate_readback Y e G p q v (hu v hv).1 (hu v hv).2)
  exact baseProductFourLinear_det_pos _ _ (G.radius_pos p) (G.radius_pos q)

#print axioms baseProductFourLinear_det_pos
#print axioms baseProduct_original_positive4
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
