import DG11R1005E4Linear
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.style.haveILetI false
open Set Metric DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1005
open KnotHolonomy.Dots.SharedGeometry
variable (r:ℝ) (hr:0<r)
local notation "U" => ball (0:E4) r
local notation "z" => (⟨(0:E4),mem_ball_self hr⟩ : U)
local notation "B" => ({z}:Set U)ᶜ
local notation "T" => ({(0:E4)}:Set E4)ᶜ

theorem ball_inclusion_avoids : MapsTo (singularSubspaceInclusion U) B T :=
 fun _x hx h=>hx (Subtype.ext h)

def ballLinear (L:E4≃L[ℝ]E4) : C(U,E4) :=
 (L:C(E4,E4)).comp (singularSubspaceInclusion U)

theorem ballLinear_avoids (L:E4≃L[ℝ]E4) : MapsTo (ballLinear r L) B T :=
 fun _x hx h=>hx (Subtype.ext (L.injective (h.trans L.map_zero.symm)))

/-- A real punctured straight homotopy computes the ORIGINAL relative map
on a ball; the right side is normalized by the actual ball-inclusion map. -/
theorem ball_map_sign_of_homotopy (L:E4≃L[ℝ]E4) (F:C(U,E4))
 (hF:MapsTo F B T)
 (avoid:∀w:U,w≠z→∀s:I,L w+(s:ℝ) • (F w-L w)≠0) :
 integralRelativeHomologyMap 4 F hF =
 (SignType.sign (LinearMap.det L.toLinearMap):ℤ) •
   integralRelativeHomologyMap 4 (singularSubspaceInclusion U) (ball_inclusion_avoids r hr) := by
 let Q:(singularPairRestriction (ballLinear r L) (ballLinear_avoids r hr L)).Homotopy
   (singularPairRestriction F hF):={
   toFun:=fun p=>⟨L p.2.val.val+(p.1:ℝ) • (F p.2.val-L p.2.val.val),
     avoid p.2.val (fun h=>p.2.property h) p.1⟩
   continuous_toFun:=by
     have hs:Continuous (fun p:I×↥B=>(p.1:ℝ)):=continuous_subtype_val.comp continuous_fst
     have hx:Continuous (fun p:I×↥B=>p.2.val):=continuous_subtype_val.comp continuous_snd
     have hl:Continuous (fun p:I×↥B=>L p.2.val.val):=
       L.continuous.comp (continuous_subtype_val.comp hx)
     exact (hl.add (hs.smul ((F.continuous.comp hx).sub hl))).subtype_mk _
   map_zero_left:=fun x=>by
     apply Subtype.ext
     change L x.val.val+(0:ℝ) • (F x.val-L x.val.val)=L x.val.val
     simp
   map_one_left:=fun x=>by
     apply Subtype.ext
     change L x.val.val+(1:ℝ) • (F x.val-L x.val.val)=F x.val
     simp }
 letI : Subsingleton (integralSingularHomology 4 E4):=
   integralSingularHomology_subsingleton_of_contractible 4 (by norm_num) E4
 have he:integralRelativeHomologyMap 4 (ballLinear r L) (ballLinear_avoids r hr L)=
   integralRelativeHomologyMap 4 F hF:=
   integralRelativeHomologyMap_eq_of_restriction_homotopic 3 _ _ _ _ _ _ ⟨Q⟩
 rw [←he]
 have hc:=integralRelativeHomologyMap_comp 4 (singularSubspaceInclusion U) (L:C(E4,E4))
   (ball_inclusion_avoids r hr) (linear_puncture L)
 change integralRelativeHomologyMap 4 ((L:C(E4,E4)).comp (singularSubspaceInclusion U)) _ = _
 rw [hc,e4_linear_relative_degree]
 rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1005
