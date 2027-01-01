import P040NormalBoxBaseClass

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
open DG01 DG01.RationalCap DG07 P040DG06 PD04

def baseProductPairLinear (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (V 4 × V 4) ≃L[ℝ] (V 4 × V 4) :=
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

def baseProductEightLinear (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : V 8 ≃L[ℝ] V 8 :=
  originalPositiveProductCoordinates.symm.trans
    ((baseProductPairLinear r s hr hs).trans originalPositiveProductCoordinates)

theorem baseProductEightLinear_det_pos (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    0 < (baseProductEightLinear r s hr hs).toContinuousLinearMap.det := by
  have h := LinearMap.det_conj (baseProductPairLinear r s hr hs).toLinearMap
    originalPositiveProductCoordinates.toLinearEquiv
  have eq : (baseProductEightLinear r s hr hs).toContinuousLinearMap.det =
      (baseProductPairLinear r s hr hs).toContinuousLinearMap.det := h
  rw [eq]
  exact baseProductPairLinear_det_pos r s hr hs

theorem baseProductEightLinear_read (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (v : V 8) :
    baseProductEightLinear r s hr hs v = originalPositiveProductCoordinates
      (r • blockProj44 false v,s • blockProj44 true v) := by
  change originalPositiveProductCoordinates
    (baseScaleLinear r hr (blockProj44 false v),baseScaleLinear s hs (blockProj44 true v)) = _
  rw [baseScaleLinear_read,baseScaleLinear_read]

variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 4)) (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def baseProductMap (p q : Y) : C(V 8,Y × Y) :=
  ((normalBoxBaseMap Y e G p).comp (blockProj44 false)).prodMk
    ((normalBoxBaseMap Y e G q).comp (blockProj44 true))

theorem baseProduct_in_chart (p q : Y) (v : V 8) :
    baseProductMap Y e G p q v ∈ (boxProductChart Y e (p,q)).source := by
  refine ⟨⟨(e p).map_target ?_,(e q).map_target ?_⟩,trivial⟩
  · change normalCoordinate Y e p (G.radius p) (blockProj44 false v) ∈ (e p).target
    simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside p 1 (blockProj44 false v)
  · change normalCoordinate Y e q (G.radius q) (blockProj44 true v) ∈ (e q).target
    simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside q 1 (blockProj44 true v)

theorem baseProduct_avoids (p q : Y) :
    MapsTo (baseProductMap Y e G p q) ({(0:V 8)}ᶜ) ({(p,q)}ᶜ) := by
  intro v hv hpq
  have hleft : blockProj44 false v = 0 := by
    by_contra hn
    exact normalBoxBaseMap_off_zero Y e G p hn (congrArg Prod.fst hpq)
  have hright : blockProj44 true v = 0 := by
    by_contra hn
    exact normalBoxBaseMap_off_zero Y e G q hn (congrArg Prod.snd hpq)
  have h : originalPositiveProductCoordinates.symm v = 0 := Prod.ext hleft hright
  exact hv (originalPositiveProductCoordinates.symm.injective (h.trans (map_zero _).symm))

theorem baseProduct_coordinate_readback (p q : Y) (v : V 8)
    (hleft : PD06.clamped4 (blockProj44 false v) = blockProj44 false v)
    (hright : PD06.clamped4 (blockProj44 true v) = blockProj44 true v) :
    boxProductChart Y e (p,q) (baseProductMap Y e G p q v) - boxProductChart Y e (p,q) (p,q) =
      baseProductEightLinear (G.radius p) (G.radius q) (G.radius_pos p) (G.radius_pos q) v := by
  have hl : e p (normalBoxBaseMap Y e G p (blockProj44 false v)) =
      normalCoordinate Y e p (G.radius p) (blockProj44 false v) :=
    (e p).right_inv (by
      simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside p 1 (blockProj44 false v))
  have hr : e q (normalBoxBaseMap Y e G q (blockProj44 true v)) =
      normalCoordinate Y e q (G.radius q) (blockProj44 true v) :=
    (e q).right_inv (by
      simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside q 1 (blockProj44 true v))
  change originalPositiveProductCoordinates
    (e p (normalBoxBaseMap Y e G p (blockProj44 false v)),
      e q (normalBoxBaseMap Y e G q (blockProj44 true v))) -
      originalPositiveProductCoordinates (e p p,e q q) = _
  rw [hl,hr,baseProductEightLinear_read,←map_sub]
  congr 1
  apply Prod.ext <;> dsimp [normalCoordinate]
  · rw [hleft]
    abel
  · rw [hright]
    abel

/-- The exact original rational positive-eight class is preserved by
these independent base maps at every ordered point pair. -/
theorem baseProduct_original_positive8 (p q : Y) :
    P040DG11.Coefficient.supportMap coeff 8 ({(0:V 8)} : Set (V 8)) ({(p,q)} : Set (Y × Y))
      (baseProductMap Y e G p q) (baseProduct_avoids Y e G p q)
      ((integerToRationalRelativeH ({(0:V 8)}ᶜ) 8).hom literalEightClass) =
    PD05.primitivePointOrientation 8 literalEightClass
      (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,q) := by
  obtain ⟨U,ho,h0,hu⟩ := normalBox_coordinate_window
  apply P040DG11.positive_parametrization_rational 8 (by simp [V])
    (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,q)
    (baseProductMap Y e G p q) (baseProduct_avoids Y e G p q) U ho h0
    (fun v _ => baseProduct_in_chart Y e G p q v)
    (baseProductEightLinear (G.radius p) (G.radius q) (G.radius_pos p) (G.radius_pos q)) _
    (fun v hv => baseProduct_coordinate_readback Y e G p q v (hu v hv).1 (hu v hv).2)
  exact baseProductEightLinear_det_pos _ _ (G.radius_pos p) (G.radius_pos q)

#print axioms baseProductEightLinear_det_pos
#print axioms baseProduct_original_positive8
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
