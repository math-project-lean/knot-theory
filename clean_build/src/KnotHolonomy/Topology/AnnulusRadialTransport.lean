import KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
import KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps

/-! Actual closed positive annuli and fixed-radius transport, reusing the
proved polar homeomorphism of the actual singly punctured plane. No finite
puncture avoidance, winding endpoint, boundary word, or presentation is input. -/
noncomputable section
open Set Function Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace KnotHolonomy.Topology.AnnulusRadialTransport
open FourPuncturedPlaneSinglePoint

abbrev RadiusBand (lo hi : ℝ) := ↥(Icc lo hi)
def annulusSet (a lo hi : ℝ) : Set (SinglePlane a) :=
  {p | lo ≤ ‖displacement a p‖ ∧ ‖displacement a p‖ ≤ hi}
abbrev Annulus (a lo hi : ℝ) := ↥(annulusSet a lo hi)

/-- The reused actual polar radius is exactly the displacement norm. -/
theorem polar_radius (a : ℝ) (p : SinglePlane a) :
    ((polarHomeomorph a p).2 : ℝ) = ‖displacement a p‖ := by
  change ((homeomorphUnitSphereProd ℂ) (toNonzero a p)).2.val = ‖displacement a p‖
  simp only [homeomorphUnitSphereProd_apply_snd_coe, toNonzero]

def annulusToProduct (a lo hi : ℝ) (p : Annulus a lo hi) : Circle × RadiusBand lo hi :=
  ((polarHomeomorph a p.val).1, ⟨(polarHomeomorph a p.val).2.val, by
    simpa only [annulusSet, mem_ofPred_eq, mem_Icc, polar_radius] using p.property⟩)

def productToAnnulus (a lo hi : ℝ) (hlo : 0 < lo) (zr : Circle × RadiusBand lo hi) : Annulus a lo hi :=
  ⟨(polarHomeomorph a).symm (zr.1, ⟨zr.2.val, hlo.trans_le zr.2.property.1⟩), by
    change lo ≤ ‖displacement a _‖ ∧ ‖displacement a _‖ ≤ hi
    rw [← polar_radius]
    rw [Homeomorph.apply_symm_apply]
    exact zr.2.property⟩

/-- The literal closed annular subspace is homeomorphic to Circle times its closed radius interval. -/
def annulusPolarHomeomorph (a lo hi : ℝ) (hlo : 0 < lo) :
    Annulus a lo hi ≃ₜ (Circle × RadiusBand lo hi) where
  toFun := annulusToProduct a lo hi
  invFun := productToAnnulus a lo hi hlo
  left_inv p := by
    apply Subtype.ext
    change (polarHomeomorph a).symm (polarHomeomorph a p.val) = p.val
    exact (polarHomeomorph a).symm_apply_apply p.val
  right_inv zr := by
    apply Prod.ext
    · change (polarHomeomorph a ((polarHomeomorph a).symm
        (zr.1, ⟨zr.2.val, hlo.trans_le zr.2.property.1⟩))).1 = zr.1
      rw [Homeomorph.apply_symm_apply]
    · apply Subtype.ext
      change (polarHomeomorph a ((polarHomeomorph a).symm
        (zr.1, ⟨zr.2.val, hlo.trans_le zr.2.property.1⟩))).2.val = zr.2.val
      rw [Homeomorph.apply_symm_apply]
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_fst.comp ((polarHomeomorph a).continuous.comp continuous_subtype_val)
    · apply Continuous.subtype_mk
      exact continuous_subtype_val.comp
        (continuous_snd.comp ((polarHomeomorph a).continuous.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (polarHomeomorph a).symm.continuous.comp
    apply Continuous.prodMk
    · exact continuous_fst
    · apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_snd

@[simp] theorem annulusPolar_radius (a lo hi : ℝ) (hlo : 0 < lo) (p : Annulus a lo hi) :
    ((annulusPolarHomeomorph a lo hi hlo p).2 : ℝ) = ‖displacement a p.val‖ :=
  polar_radius a p.val

def circleAtRadius (lo hi : ℝ) (r0 : RadiusBand lo hi) : C(Circle, Circle × RadiusBand lo hi) :=
  ⟨fun z => (z, r0), continuous_id.prodMk continuous_const⟩
def circleProjection (lo hi : ℝ) : C(Circle × RadiusBand lo hi, Circle) := ⟨Prod.fst, continuous_fst⟩

/-- Actual radius interpolation remains in the closed band, including its endpoints. -/
def productDeformation (lo hi : ℝ) (r0 : RadiusBand lo hi)
    (tp : unitInterval × (Circle × RadiusBand lo hi)) : Circle × RadiusBand lo hi :=
  (tp.2.1, ⟨(1 - (tp.1 : ℝ)) * tp.2.2.val + (tp.1 : ℝ) * r0.val, by
    exact (convex_Icc lo hi) tp.2.2.property r0.property
      (sub_nonneg.mpr tp.1.property.2) tp.1.property.1 (by ring)⟩)

def productDeformationHomotopy (lo hi : ℝ) (r0 : RadiusBand lo hi) :
    (ContinuousMap.id (Circle × RadiusBand lo hi)).Homotopy
      ((circleAtRadius lo hi r0).comp (circleProjection lo hi)) where
  toFun := productDeformation lo hi r0
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_fst.comp continuous_snd
    · apply Continuous.subtype_mk
      have ht : Continuous (fun tp : unitInterval × (Circle × RadiusBand lo hi) => (tp.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hr : Continuous (fun tp : unitInterval × (Circle × RadiusBand lo hi) => tp.2.2.val) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      exact ((continuous_const.sub ht).mul hr).add (ht.mul continuous_const)
  map_zero_left p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [productDeformation]
  map_one_left p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [productDeformation, circleAtRadius, circleProjection]

theorem productDeformation_fixed (lo hi : ℝ) (r0 : RadiusBand lo hi) (t : unitInterval) (z : Circle) :
    productDeformation lo hi r0 (t, circleAtRadius lo hi r0 z) = circleAtRadius lo hi r0 z := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1 - (t : ℝ)) * r0.val + (t : ℝ) * r0.val = r0.val
    ring



/-- Actual fixed-radius circle inclusion in the literal annulus. -/
def annulusCircleMap (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi) : C(Circle, Annulus a lo hi) :=
  ((annulusPolarHomeomorph a lo hi hlo).symm : C(Circle × RadiusBand lo hi, Annulus a lo hi)).comp
    (circleAtRadius lo hi r0)

/-- Actual angular projection of the literal annulus. -/
def annulusRadialMap (a lo hi : ℝ) (hlo : 0 < lo) : C(Annulus a lo hi, Circle) :=
  (circleProjection lo hi).comp (annulusPolarHomeomorph a lo hi hlo : C(Annulus a lo hi, Circle × RadiusBand lo hi))

@[simp] theorem annulusPolar_circle (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi) (z : Circle) :
    annulusPolarHomeomorph a lo hi hlo (annulusCircleMap a lo hi hlo r0 z) = (z, r0) := by
  change (annulusPolarHomeomorph a lo hi hlo)
    ((annulusPolarHomeomorph a lo hi hlo).symm (z, r0)) = (z, r0)
  exact (annulusPolarHomeomorph a lo hi hlo).apply_symm_apply (z, r0)

@[simp] theorem annulusCircle_radius (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi) (z : Circle) :
    ‖displacement a (annulusCircleMap a lo hi hlo r0 z).val‖ = r0.val := by
  rw [← annulusPolar_radius a lo hi hlo (annulusCircleMap a lo hi hlo r0 z), annulusPolar_circle]

@[simp] theorem annulusRadial_circle (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi) (z : Circle) :
    annulusRadialMap a lo hi hlo (annulusCircleMap a lo hi hlo r0 z) = z := by
  change (annulusPolarHomeomorph a lo hi hlo (annulusCircleMap a lo hi hlo r0 z)).1 = z
  rw [annulusPolar_circle]

def annulusDeformation (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi)
    (tp : unitInterval × Annulus a lo hi) : Annulus a lo hi :=
  (annulusPolarHomeomorph a lo hi hlo).symm
    (productDeformation lo hi r0 (tp.1, annulusPolarHomeomorph a lo hi hlo tp.2))

/-- Actual jointly continuous deformation in the actual closed norm-band subspace. -/
def annulusDeformationHomotopy (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi) :
    (ContinuousMap.id (Annulus a lo hi)).Homotopy
      ((annulusCircleMap a lo hi hlo r0).comp (annulusRadialMap a lo hi hlo)) where
  toFun := annulusDeformation a lo hi hlo r0
  continuous_toFun := (annulusPolarHomeomorph a lo hi hlo).symm.continuous.comp
    ((productDeformationHomotopy lo hi r0).continuous.comp
      (continuous_fst.prodMk ((annulusPolarHomeomorph a lo hi hlo).continuous.comp continuous_snd)))
  map_zero_left p := by
    change (annulusPolarHomeomorph a lo hi hlo).symm
      ((productDeformationHomotopy lo hi r0) (0, annulusPolarHomeomorph a lo hi hlo p)) = p
    rw [ContinuousMap.Homotopy.apply_zero]
    exact (annulusPolarHomeomorph a lo hi hlo).symm_apply_apply p
  map_one_left p := by
    change (annulusPolarHomeomorph a lo hi hlo).symm
      ((productDeformationHomotopy lo hi r0) (1, annulusPolarHomeomorph a lo hi hlo p)) = _
    rw [ContinuousMap.Homotopy.apply_one]
    rfl

/-- Every actual point at the chosen radius is fixed for every deformation time. -/
theorem annulusDeformation_fixed (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi)
    (p : Annulus a lo hi) (hp : ‖displacement a p.val‖ = r0.val) (t : unitInterval) :
    annulusDeformation a lo hi hlo r0 (t, p) = p := by
  apply (annulusPolarHomeomorph a lo hi hlo).injective
  change (annulusPolarHomeomorph a lo hi hlo)
    ((annulusPolarHomeomorph a lo hi hlo).symm
      (productDeformation lo hi r0 (t, annulusPolarHomeomorph a lo hi hlo p))) = _
  rw [Homeomorph.apply_symm_apply]
  have hprod : annulusPolarHomeomorph a lo hi hlo p =
      circleAtRadius lo hi r0 (annulusPolarHomeomorph a lo hi hlo p).1 := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (annulusPolar_radius a lo hi hlo p).trans hp
  rw [hprod]
  exact productDeformation_fixed lo hi r0 t _

/-- Exact fixed-basepoint equality of actual inclusion after actual radial projection. -/
theorem annulusRetraction_base (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi)
    (p : Annulus a lo hi) (hp : ‖displacement a p.val‖ = r0.val) :
    annulusCircleMap a lo hi hlo r0 (annulusRadialMap a lo hi hlo p) = p := by
  calc
    _ = (annulusDeformationHomotopy a lo hi hlo r0) (1, p) :=
      ((annulusDeformationHomotopy a lo hi hlo r0).apply_one p).symm
    _ = p := annulusDeformation_fixed a lo hi hlo r0 p hp 1

/-- The actual radial image loop re-included at the fixed radius, with exact endpoint casts. -/
def radialLoop (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi)
    (b : Annulus a lo hi) (hb : ‖displacement a b.val‖ = r0.val) (p : Path b b) : Path b b :=
  (p.map ((annulusCircleMap a lo hi hlo r0).comp (annulusRadialMap a lo hi hlo)).continuous).cast
    (annulusRetraction_base a lo hi hlo r0 b hb).symm (annulusRetraction_base a lo hi hlo r0 b hb).symm

/-- Actual endpoint-relative loop homotopy, derived from the constructed strong radial deformation. -/
def radialLoopHomotopy (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi)
    (b : Annulus a lo hi) (hb : ‖displacement a b.val‖ = r0.val) (p : Path b b) :
    p.Homotopy (radialLoop a lo hi hlo r0 b hb p) :=
  FourPuncturedPlaneBasedMaps.basedMappedLoopHomotopy b b (ContinuousMap.id (Annulus a lo hi))
    ((annulusCircleMap a lo hi hlo r0).comp (annulusRadialMap a lo hi hlo)) rfl
    (annulusRetraction_base a lo hi hlo r0 b hb) (annulusDeformationHomotopy a lo hi hlo r0)
    (fun t => annulusDeformation_fixed a lo hi hlo r0 b hb t) p

/-- Native actual fundamental-group classes agree by the proved actual relative path homotopy. -/
theorem loop_class_eq_radial (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi)
    (b : Annulus a lo hi) (hb : ‖displacement a b.val‖ = r0.val) (p : Path b b) :
    FundamentalGroup.fromPath ⟦p⟧ = FundamentalGroup.fromPath ⟦radialLoop a lo hi hlo r0 b hb p⟧ :=
  Quotient.sound ⟨radialLoopHomotopy a lo hi hlo r0 b hb p⟩




/-- Literal actual coordinates of the chosen-radius circle, for concrete puncture-avoidance callers. -/
theorem annulusCircle_val (a lo hi : ℝ) (hlo : 0 < lo) (r0 : RadiusBand lo hi) (z : Circle) :
    (annulusCircleMap a lo hi hlo r0 z).val.val =
      ![a + r0.val * (z : ℂ).re, r0.val * (z : ℂ).im] := by
  change ![a + (r0.val • (z : ℂ)).re, (r0.val • (z : ℂ)).im] = _
  funext k
  fin_cases k <;> simp

/-- Literal normalized complex displacement of the actual annular projection. -/
theorem annulusRadial_val (a lo hi : ℝ) (hlo : 0 < lo) (p : Annulus a lo hi) :
    (annulusRadialMap a lo hi hlo p : ℂ) =
      ‖displacement a p.val‖⁻¹ • displacement a p.val := by
  change ((homeomorphUnitSphereProd ℂ) (toNonzero a p.val)).1.val = _
  simp only [homeomorphUnitSphereProd_apply_fst_coe, toNonzero]

end KnotHolonomy.Topology.AnnulusRadialTransport
