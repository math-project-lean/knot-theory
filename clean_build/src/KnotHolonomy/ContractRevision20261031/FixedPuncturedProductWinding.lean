import KnotHolonomy.Topology.ComplexLinearLocalWinding
import Mathlib.Analysis.Convex.Basic

/-!
The one bounded chart homotopy needed for the original meridian comparison.
Inside a product of two open balls, contract the base to its actual centre
and change only the positive normal radius. An actual circle path removes
the initial phase. The existing genuine circle winding equality then
passes through an arbitrary continuous chart map, with the literal trace
of the homotopy retaining its moving basepoint. No inverse-function or
new fundamental-group classification is used. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261031.FixedPuncturedProductWinding
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev PuncturedProductBall (b : E) (R : ℝ) :=
  {p : E × ℂ // ‖p.1-b‖<R ∧ ‖p.2‖<R ∧ p.2≠0}

def puncturedProductNormal (b : E) (R : ℝ) :
    C(PuncturedProductBall b R,NonzeroComplex) where
  toFun p := ⟨p.val.2,p.property.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp continuous_subtype_val

def puncturedProductSection (b : E) (R r : ℝ) (hr : 0<r) (hrR : r<R) :
    C(Circle,PuncturedProductBall b R) where
  toFun w := ⟨(b,r • (w : ℂ)),by
    refine ⟨by simpa using hr.trans hrR,?_,smul_ne_zero hr.ne' (Circle.coe_ne_zero w)⟩
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hr,Circle.norm_coe,mul_one] using hrR⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hs : Continuous (fun w : Circle => r • (w : ℂ)) :=
      (continuous_subtype_val : Continuous (fun w : Circle => (w : ℂ))).const_smul r
    exact (continuous_const : Continuous (fun _ : Circle => b)).prodMk hs

private theorem radialLength_mem (b : E) (R r : ℝ) (hr : 0<r) (hrR : r<R)
    (t : I) (p : PuncturedProductBall b R) :
    (1-(t : ℝ))*‖p.val.2‖+(t : ℝ)*r∈Ioo (0 : ℝ) R := by
  have h := (convex_Ioo (0 : ℝ) R).lineMap_mem
    (show ‖p.val.2‖∈Ioo (0 : ℝ) R from
      ⟨norm_pos_iff.mpr p.property.2.2,p.property.2.1⟩) ⟨hr,hrR⟩ t.property
  have he : (1-(t : ℝ))*‖p.val.2‖+(t : ℝ)*r =
      (t : ℝ)*(r-‖p.val.2‖)+‖p.val.2‖ := by ring
  rw [he]
  simpa only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,smul_eq_mul] using h

/-- Both the base and normal radius remain in the SAME chosen chart box;
the positive radius gives zero avoidance for the entire homotopy. -/
def puncturedProductRadialHomotopy (b : E) (R r : ℝ) (hr : 0<r) (hrR : r<R) :
    (ContinuousMap.id (PuncturedProductBall b R)).Homotopy
      ((puncturedProductSection b R r hr hrR).comp
        ((⟨unitDirection,unitDirection_continuous⟩ : C(NonzeroComplex,Circle)).comp
          (puncturedProductNormal b R))) where
  toFun tp := ⟨((1-(tp.1 : ℝ)) • (tp.2.val.1-b)+b,
      ((1-(tp.1 : ℝ))*‖tp.2.val.2‖+(tp.1 : ℝ)*r) •
        (unitDirection (puncturedProductNormal b R tp.2) : ℂ)),by
    have hl := radialLength_mem b R r hr hrR tp.1 tp.2
    refine ⟨?_,?_,smul_ne_zero hl.1.ne' (Circle.coe_ne_zero _)⟩
    · rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr tp.1.property.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [tp.1.property.1])).trans_lt
        tp.2.property.1
    · simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hl.1,Circle.norm_coe,mul_one] using hl.2⟩
  continuous_toFun := by
    have ht : Continuous (fun tp : I × PuncturedProductBall b R => (tp.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun tp : I × PuncturedProductBall b R => tp.2.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have hn : Continuous (fun tp : I × PuncturedProductBall b R => tp.2.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    have hu : Continuous (fun tp : I × PuncturedProductBall b R =>
        (unitDirection (puncturedProductNormal b R tp.2) : ℂ)) :=
      continuous_subtype_val.comp (unitDirection_continuous.comp
        ((puncturedProductNormal b R).continuous.comp continuous_snd))
    apply Continuous.subtype_mk
    exact (((continuous_const.sub ht).smul (hx.sub continuous_const)).add continuous_const).prodMk
      ((((continuous_const.sub ht).mul hn.norm).add (ht.mul continuous_const)).smul hu)
  map_zero_left p := by
    apply Subtype.ext
    apply Prod.ext
    · simp
    · change ((1-(0 : ℝ))*‖p.val.2‖+(0 : ℝ)*r) •
        (unitDirection (puncturedProductNormal b R p) : ℂ) = p.val.2
      rw [unitDirection_coe]
      simp only [sub_zero,one_mul,zero_mul,add_zero,puncturedProductNormal,
        ContinuousMap.coe_mk,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr p.property.2.2),one_smul]
  map_one_left p := by
    apply Subtype.ext
    apply Prod.ext <;> simp [puncturedProductSection]

/-- An actual circle path removes the initial phase; the two endpoint
maps and their actual basepoint trace are retained. -/
def puncturedProductBasedHomotopy (b : E) (R r : ℝ) (hr : 0<r) (hrR : r<R)
    (f : C(Circle,PuncturedProductBall b R)) :
    f.Homotopy ((puncturedProductSection b R r hr hrR).comp
      (basedDirectionMap ((puncturedProductNormal b R).comp f))) := by
  let n := (puncturedProductNormal b R).comp f
  let sec := puncturedProductSection b R r hr hrR
  let theta := unitDirection (n 1)
  let p : Path theta (1 : Circle) := PathConnectedSpace.somePath theta 1
  let H0 := (puncturedProductRadialHomotopy b R r hr hrR).compContinuousMap f
  let H1 : (sec.comp
      ((⟨unitDirection,unitDirection_continuous⟩ : C(NonzeroComplex,Circle)).comp n)).Homotopy
      (sec.comp (basedDirectionMap n)) := {
    toFun := fun tw => sec (p tw.1 * basedDirectionMap n tw.2)
    continuous_toFun := sec.continuous.comp
      ((p.continuous.comp continuous_fst).mul ((basedDirectionMap n).continuous.comp continuous_snd))
    map_zero_left := by
      intro w
      change sec (p 0 * basedDirectionMap n w)=sec (unitDirection (n w))
      rw [p.source]
      congr 1
      simp [theta,basedDirectionMap,mul_assoc,mul_comm,mul_left_comm]
    map_one_left := by
      intro w
      change sec (p 1 * basedDirectionMap n w)=sec (basedDirectionMap n w)
      rw [p.target,one_mul] }
  exact H0.trans H1

/-- The small endpoint cast introduces only the endpoint equality of the
literal homotopy trace, and agrees with the original based map. -/
theorem homotopy_based_transport_ofEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : f.Homotopy g) (x : X) (y : Y) (hy : g x=y)
    (a : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((H.evalAt x).cast rfl hy.symm)
      (FundamentalGroup.map f x a)=FundamentalGroup.mapOfEq g hy a := by
  subst y
  simpa only [Path.cast_rfl_rfl,mapOfEq_rfl] using homotopy_based_transport H x a

/-- A proved actual normal winding +1 or -1 passes through the SAME original
chart map. The required moving basepoint is supplied by the constructed
homotopy rather than assumed as a conjugacy symbol. -/
theorem puncturedProduct_winding_transport {Y : Type} [TopologicalSpace Y]
    (b : E) (R r : ℝ) (hr : 0<r) (hrR : r<R)
    (post : C(PuncturedProductBall b R,Y)) (f : C(Circle,PuncturedProductBall b R))
    (hw : FundamentalGroup.mapOfEq
        (basedDirectionMap ((puncturedProductNormal b R).comp f)) (basedDirectionMap_one _)
        positiveClass=positiveClass ∨
      FundamentalGroup.mapOfEq
        (basedDirectionMap ((puncturedProductNormal b R).comp f)) (basedDirectionMap_one _)
        positiveClass=positiveClass⁻¹) :
    ∃ p : Path (post (f 1)) (post (puncturedProductSection b R r hr hrR 1)),
      FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map (post.comp f) 1 positiveClass)=
        FundamentalGroup.map (post.comp (puncturedProductSection b R r hr hrR)) 1 positiveClass ∨
      FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map (post.comp f) 1 positiveClass)=
        (FundamentalGroup.map (post.comp (puncturedProductSection b R r hr hrR)) 1 positiveClass)⁻¹ := by
  let sec := puncturedProductSection b R r hr hrR
  let n := (puncturedProductNormal b R).comp f
  let k := post.comp sec
  let H := (ContinuousMap.Homotopy.refl post).comp
    (puncturedProductBasedHomotopy b R r hr hrR f)
  have hy : (k.comp (basedDirectionMap n)) 1=k 1 := by
    change k (basedDirectionMap n 1)=k 1
    rw [basedDirectionMap_one]
  let p : Path (post (f 1)) (k 1) := (H.evalAt 1).cast rfl hy.symm
  have h := homotopy_based_transport_ofEq H 1 (k 1) hy positiveClass
  have hc := mapOfEq_comp (b:=(1 : Circle)) (c:=(1 : Circle))
    (f:=basedDirectionMap n) (hf:=basedDirectionMap_one n) (d:=k 1) (k:=k) (hk:=rfl)
  change FundamentalGroup.mapOfEq (k.comp (basedDirectionMap n)) hy=
    (FundamentalGroup.mapOfEq k rfl).comp
      (FundamentalGroup.mapOfEq (basedDirectionMap n) (basedDirectionMap_one n)) at hc
  change FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.map (post.comp f) 1 positiveClass) =
    FundamentalGroup.mapOfEq (k.comp (basedDirectionMap n)) hy positiveClass at h
  rw [hc,MonoidHom.comp_apply,mapOfEq_rfl] at h
  refine ⟨p,?_⟩
  rcases hw with hw | hw
  · exact Or.inl (h.trans (congrArg (FundamentalGroup.map k 1) hw))
  · exact Or.inr (h.trans ((congrArg (FundamentalGroup.map k 1) hw).trans (map_inv _ _)))

#print axioms puncturedProductRadialHomotopy
#print axioms puncturedProductBasedHomotopy
#print axioms homotopy_based_transport_ofEq
#print axioms puncturedProduct_winding_transport
end KnotHolonomy.ContractRevision20261031.FixedPuncturedProductWinding
end
