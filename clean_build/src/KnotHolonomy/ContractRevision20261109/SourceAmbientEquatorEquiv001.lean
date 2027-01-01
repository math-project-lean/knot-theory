import KnotHolonomy.ContractRevision20261109.SourceAmbientFourCover001

/-! The actual opposite-ray overlap retracts onto the SAME original
Sphere2 by the fixed reflected spatial projection. Its forward map is
not a newly chosen homology generator or degree normalization. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory Limits AlgebraicTopology Metric
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceAmbientEquatorEquiv001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open SourceAmbientFourCover001

def ambientSpatialLift : C(ℝ × E3,E4) where
  toFun q:=WithLp.toLp 2 ![q.1,q.2 0,q.2 1,-q.2 2]
  continuous_toFun:=by
    apply (PiLp.continuous_toLp 2 (fun _:Fin 4=>ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

theorem ambientSpatialLift_first (s:ℝ) (w:E3) : ambientSpatialLift (s,w) 0=s := rfl

theorem ambientSpatialLift_spatial (s:ℝ) (w:E3) :
    orientedSpatialPart (ambientSpatialLift (s,w))=w := by
  ext i
  fin_cases i <;> simp [ambientSpatialLift,orientedSpatialPart]

theorem ambientSpatialLift_reconstruct (w:E4) :
    ambientSpatialLift (w 0,orientedSpatialPart w)=w := by
  ext i
  fin_cases i <;> simp [ambientSpatialLift,orientedSpatialPart]

theorem orientedSpatialPart_zero : orientedSpatialPart (0:E4)=0 := by
  ext i
  fin_cases i <;> simp [orientedSpatialPart]

theorem ambientSpatialLift_ne_zero (s:ℝ) (w:E3) (hw:w≠0) :
    ambientSpatialLift (s,w)≠0 := by
  intro h
  apply hw
  have hs:=congrArg orientedSpatialPart h
  simpa only [ambientSpatialLift_spatial,orientedSpatialPart_zero] using hs

theorem originalSphereVector_ne_zero (q:Sphere2) : (q:E3)≠0 := by
  intro h
  have hn:‖(q:E3)‖=1:=mem_sphere_zero_iff_norm.mp q.property
  rw [h,norm_zero] at hn
  exact zero_ne_one hn

def ambientEquatorSection : C(Sphere2,ambientEquatorOpen) where
  toFun q:=⟨⟨ambientSpatialLift (0,(q:E3)),
    ambientSpatialLift_ne_zero 0 _ (originalSphereVector_ne_zero q)⟩,by
      apply (ambientEquatorOpen_iff _).mpr
      rw [ambientSpatialLift_spatial]
      exact originalSphereVector_ne_zero q⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ambientSpatialLift.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)

theorem ambientEquatorProjection_section :
    ambientEquatorProjection.comp ambientEquatorSection=ContinuousMap.id Sphere2 := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  change (ambientEquatorProjection (ambientEquatorSection q):E3)=(q:E3)
  rw [ambientEquatorProjection_value]
  change ‖orientedSpatialPart (ambientSpatialLift (0,(q:E3)))‖⁻¹ •
    orientedSpatialPart (ambientSpatialLift (0,(q:E3)))=(q:E3)
  rw [ambientSpatialLift_spatial,mem_sphere_zero_iff_norm.mp q.property,inv_one,one_smul]

def ambientEquatorScale (p:ambientEquatorOpen) (t:I) : ℝ :=
  (1-(t:ℝ))*‖ambientEquatorSpatial p‖⁻¹+(t:ℝ)

theorem ambientEquatorScale_pos (p:ambientEquatorOpen) (t:I) :
    0<ambientEquatorScale p t := by
  have hn:0<‖ambientEquatorSpatial p‖:=norm_pos_iff.mpr (ambientEquatorSpatial_ne_zero p)
  by_cases ht:(t:ℝ)=1
  · simp [ambientEquatorScale,ht]
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)) (inv_pos.mpr hn))
      t.property.1

def ambientEquatorRaw (t:I) (p:ambientEquatorOpen) : E4 :=
  ambientSpatialLift ((t:ℝ)*p.val.val 0,ambientEquatorScale p t • ambientEquatorSpatial p)

theorem ambientEquatorRaw_spatial (t:I) (p:ambientEquatorOpen) :
    orientedSpatialPart (ambientEquatorRaw t p)=ambientEquatorScale p t • ambientEquatorSpatial p :=
  ambientSpatialLift_spatial _ _

theorem ambientEquatorRaw_spatial_ne_zero (t:I) (p:ambientEquatorOpen) :
    orientedSpatialPart (ambientEquatorRaw t p)≠0 := by
  rw [ambientEquatorRaw_spatial]
  exact smul_ne_zero (ambientEquatorScale_pos p t).ne' (ambientEquatorSpatial_ne_zero p)

theorem ambientEquatorRaw_ne_zero (t:I) (p:ambientEquatorOpen) : ambientEquatorRaw t p≠0 :=
  ambientSpatialLift_ne_zero _ _
    (smul_ne_zero (ambientEquatorScale_pos p t).ne' (ambientEquatorSpatial_ne_zero p))

theorem ambientEquatorRaw_continuous :
    Continuous (fun q:I×ambientEquatorOpen=>ambientEquatorRaw q.1 q.2) := by
  have ht:Continuous (fun q:I×ambientEquatorOpen=>(q.1:ℝ)):=
    continuous_subtype_val.comp continuous_fst
  have hv:Continuous (fun q:I×ambientEquatorOpen=>q.2.val.val):=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hs:Continuous (fun q:I×ambientEquatorOpen=>ambientEquatorSpatial q.2):=
    ambientEquatorSpatial.continuous.comp continuous_snd
  have hi:Continuous (fun q:I×ambientEquatorOpen=>‖ambientEquatorSpatial q.2‖⁻¹):=
    hs.norm.inv₀ (fun q=>norm_ne_zero_iff.mpr (ambientEquatorSpatial_ne_zero q.2))
  exact ambientSpatialLift.continuous.comp
    ((ht.mul ((EuclideanSpace.proj 0).continuous.comp hv)).prodMk
      ((((continuous_const.sub ht).mul hi).add ht).smul hs))

def ambientEquatorRadialHomotopy :
    (ambientEquatorSection.comp ambientEquatorProjection).Homotopy
      (ContinuousMap.id ambientEquatorOpen) where
  toFun q:=⟨⟨ambientEquatorRaw q.1 q.2,ambientEquatorRaw_ne_zero q.1 q.2⟩,
    (ambientEquatorOpen_iff _).mpr (ambientEquatorRaw_spatial_ne_zero q.1 q.2)⟩
  continuous_toFun:=ambientEquatorRaw_continuous.subtype_mk _ |>.subtype_mk _
  map_zero_left p:=by
    apply Subtype.ext
    apply Subtype.ext
    change ambientEquatorRaw 0 p=ambientSpatialLift (0,(ambientEquatorProjection p:E3))
    rw [ambientEquatorProjection_value]
    change ambientSpatialLift ((0:ℝ)*p.val.val 0,
      ((1-(0:ℝ))*‖orientedSpatialPart p.val.val‖⁻¹+0) • orientedSpatialPart p.val.val)=_
    simp only [sub_zero,one_mul,add_zero,zero_mul]
  map_one_left p:=by
    apply Subtype.ext
    apply Subtype.ext
    change ambientEquatorRaw 1 p=p.val.val
    change ambientSpatialLift ((1:ℝ)*p.val.val 0,
      ((1-(1:ℝ))*‖orientedSpatialPart p.val.val‖⁻¹+1) • orientedSpatialPart p.val.val)=_
    simpa only [sub_self,zero_mul,zero_add,one_mul,one_smul] using
      ambientSpatialLift_reconstruct p.val.val

def ambientEquatorHomotopyEquiv :
    ContinuousMap.HomotopyEquiv ambientEquatorOpen Sphere2 where
  toFun:=ambientEquatorProjection
  invFun:=ambientEquatorSection
  left_inv:=⟨ambientEquatorRadialHomotopy⟩
  right_inv:=by rw [ambientEquatorProjection_section]

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

def ambientEquatorHomologyIso (R:C) (n:ℕ) :
    (TopCat.toSSet.obj (TopCat.of ambientEquatorOpen)).homology R n ≅
      (TopCat.toSSet.obj (TopCat.of Sphere2)).homology R n :=
  ambientEquatorHomotopyEquiv.singularHomologyIso R n

theorem ambientEquatorHomologyIso_hom (R:C) (n:ℕ) :
    (ambientEquatorHomologyIso R n).hom=
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ambientEquatorProjection)) R n := rfl

#print axioms ambientEquatorHomotopyEquiv
#print axioms ambientEquatorHomologyIso_hom
end KnotHolonomy.ContractRevision20261109.SourceAmbientEquatorEquiv001
