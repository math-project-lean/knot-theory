import KnotHolonomy.ContractRevision20261109.SourceCapNormalClockHomotopy

/-! The actual native normal circle read in SOURCE quotient coordinates
induces +1 or -1 on the original positively normalized fundamental group.
This is derived from the explicit based homotopy, not from an assumed
orientation of a knot-range equality. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology ContinuousMap
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapNormalClockWinding
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapSourceNormalSign SourceCapNormalClockHomotopy

def inverseClock : C(Circle,Circle) := ⟨Inv.inv,continuous_inv⟩
theorem inverseClock_one : inverseClock 1=1 := inv_one

def inverseClockPi1 : FundamentalGroup Circle (1:Circle)→*FundamentalGroup Circle (1:Circle) :=
  FundamentalGroup.mapOfEq inverseClock inverseClock_one

theorem inverseClock_positive_path :
    (positiveLoop.map inverseClock.continuous).cast inverseClock_one.symm inverseClock_one.symm=
      positiveLoop.symm := by
  apply Path.ext
  funext t
  change (Circle.exp (2*Real.pi*(t:ℝ)))⁻¹=Circle.exp (2*Real.pi*(1-(t:ℝ)))
  rw [show 2*Real.pi*(1-(t:ℝ))=2*Real.pi+(-(2*Real.pi*(t:ℝ))) by ring,
    Circle.exp_add,Circle.exp_neg]
  simp

theorem inverseClockPi1_positive : inverseClockPi1 positiveClass=positiveClass⁻¹ := by
  rw [inverseClockPi1,FundamentalGroup.mapOfEq_apply,FundamentalGroup.inv_def]
  change Path.Homotopic.Quotient.mk
    ((positiveLoop.map inverseClock.continuous).cast inverseClock_one.symm inverseClock_one.symm)=
      Path.Homotopic.Quotient.mk positiveLoop.symm
  rw [inverseClock_positive_path]

theorem inverseClockPi1_apply (g : FundamentalGroup Circle (1:Circle)) :
    inverseClockPi1 g=g⁻¹ := by
  let k:ℤ:=Multiplicative.toAdd (circlePi1EquivInt g)
  have hg:g=positiveClass^k := by
    apply circlePi1EquivInt.injective
    rw [map_zpow,positive_generator_normalization]
    change Multiplicative.ofAdd k=Multiplicative.ofAdd (k • (1:ℤ))
    simp
  rw [hg,map_zpow,inverseClockPi1_positive]
  simpa only [zpow_neg] using (inv_zpow' positiveClass k)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def nativeClockImageLoop (p : CapSurface x) (g : Path (1:Circle) 1) : Path (1:Circle) 1 :=
  (g.map (normalClockMap x d p 0).continuous).cast
    (normalClockMap_basepoint x d p 0).symm (normalClockMap_basepoint x d p 0).symm

def signClockImageLoop (g : Path (1:Circle) 1) : Path (1:Circle) 1 :=
  (g.map (normalSignClock x d).continuous).cast
    (normalSignClock_one x d).symm (normalSignClock_one x d).symm

def nativeClockImageHomotopy (p : CapSurface x) (g : Path (1:Circle) 1) :
    (nativeClockImageLoop x d p g).Homotopy (signClockImageLoop x d g) where
  toFun q:=normalClockMap x d p q.1 (g q.2)
  continuous_toFun:=by
    change Continuous (fun q:I×I=>SourcePuncturedComplexRadial.puncturedRadial
      (normalClockPoint x d p (q.1,g q.2)))
    have hin:Continuous (fun q:I×I=>(q.1,g q.2)):=
      continuous_fst.prodMk (g.continuous.comp continuous_snd)
    exact SourcePuncturedComplexRadial.puncturedRadial.continuous.comp
      ((normalClockPoint x d p).continuous.comp hin)
  map_zero_left:=fun _=>rfl
  map_one_left:=fun t=>congrFun (congrArg DFunLike.coe (normalClockMap_one x d p)) (g t)
  prop':=by
    intro s t ht
    rcases (Set.mem_insert_iff.mp ht) with he|he
    · subst t
      change normalClockMap x d p s (g 0)=normalClockMap x d p 0 (g 0)
      rw [g.source,normalClockMap_basepoint,normalClockMap_basepoint]
    · have he':t=1:=Set.mem_singleton_iff.mp he
      subst t
      change normalClockMap x d p s (g 1)=normalClockMap x d p 0 (g 1)
      rw [g.target,normalClockMap_basepoint,normalClockMap_basepoint]

def nativeSourceClockPi1 (p : CapSurface x) :
    FundamentalGroup Circle (1:Circle)→*FundamentalGroup Circle (1:Circle) :=
  FundamentalGroup.mapOfEq (normalClockMap x d p 0) (normalClockMap_basepoint x d p 0)

theorem nativeSourceClockPi1_eq_sign (p : CapSurface x)
    (g : FundamentalGroup Circle (1:Circle)) :
    nativeSourceClockPi1 x d p g=
      FundamentalGroup.mapOfEq (normalSignClock x d) (normalSignClock_one x d) g := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk g =>
    rw [nativeSourceClockPi1,FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk (nativeClockImageLoop x d p g)=
      Path.Homotopic.Quotient.mk (signClockImageLoop x d g)
    exact Quotient.sound ⟨nativeClockImageHomotopy x d p g⟩

theorem nativeSourceClockPi1_actual (p : CapSurface x)
    (g : FundamentalGroup Circle (1:Circle)) :
    nativeSourceClockPi1 x d p g=if sourceNormalSign x d=1 then g else g⁻¹ := by
  rw [nativeSourceClockPi1_eq_sign]
  by_cases hk:sourceNormalSign x d=1
  · rw [if_pos hk]
    have he:normalSignClock x d=ContinuousMap.id Circle:=by simp [normalSignClock,hk]
    exact (FundamentalGroup.mapOfEq_congr he _ rfl g).trans (FundamentalGroup.mapOfEq_id rfl g)
  · rw [if_neg hk]
    have he:normalSignClock x d=inverseClock:=by simp [normalSignClock,hk,inverseClock]
    exact (FundamentalGroup.mapOfEq_congr he _ inverseClock_one g).trans (inverseClockPi1_apply g)

def sourceNormalInteger : ℤ := if sourceNormalSign x d=1 then 1 else -1

theorem sourceNormalInteger_cast : (sourceNormalInteger x d:ℝ)=sourceNormalSign x d := by
  rcases sourceNormalSign_cases x d with hk|hk <;> norm_num [sourceNormalInteger,hk]

theorem nativeSourceClock_positive_winding (p : CapSurface x) :
    circlePi1EquivInt (nativeSourceClockPi1 x d p positiveClass)=
      Multiplicative.ofAdd (sourceNormalInteger x d) := by
  rw [nativeSourceClockPi1_actual]
  by_cases hk:sourceNormalSign x d=1
  · simp [hk,sourceNormalInteger,positive_generator_normalization]
  · simp [hk,sourceNormalInteger,map_inv,positive_generator_normalization]

#print axioms nativeSourceClockPi1_actual
#print axioms nativeSourceClock_positive_winding
end KnotHolonomy.ContractRevision20261109.SourceCapNormalClockWinding
