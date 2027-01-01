import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SeamShellAvoidsCenteredPoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Convexity DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01
theorem physicalShell_avoids_boundaryPoint {X : Type} [TopologicalSpace X] (B : Set X)
    (p : B) (f : C(V 3,B)) (f0 : f 0 = p) (G : C(V 4,X))
    (bot : ∀ y,y 3 = -1 → G y = (f (tangentialProjection y)).val)
    (chart : GC01.Double B → Raw3 × ℝ) (u : Raw3) {r ε : ℝ} (hr : 0<r) (he : 0<ε)
    (cert : ∀ y,chart (inclusion B true (G y)) = (u + r • tanCube (tangentialProjection y),inwardTime ε y)) :
    inclusion B true p.val ∉ shellSet (capShellMaps B G) := by
  have proj0 : tangentialProjection bottomCenter = 0 := by ext i;fin_cases i <;> rfl
  have val0 : G bottomCenter = p.val := by rw [bot _ rfl,proj0,f0]
  have clk0 : chart (inclusion B true p.val) = (u,0) := by
    have eq := cert bottomCenter
    rw [val0,proj0,inwardTime_bottom _ (show bottomCenter 3 = -1 from rfl)] at eq
    have tc : tanCube 0 = 0 := by ext i; simp [tanCube,unitClamp]
    simpa [tc] using eq
  rintro ⟨side,b,π,other,t,h⟩
  let y := (integralSingularSimplexEquiv 3 _ (fourFace π (if b then 4 else 0))) t
  change inclusion B side (G y) = inclusion B true p.val at h
  have val := ((inclusion_eq_iff B side true _ _).mp h).1
  have eq := cert y
  rw [val,clk0] at eq
  apply outerFaces_miss_clamped_seam_center ε he π b other t
  refine ⟨?_,(congrArg Prod.snd eq).symm⟩
  have eq' : u = u + r • tanCube (tangentialProjection y) := congrArg Prod.fst eq
  have z : r • tanCube (tangentialProjection y) = 0 := by simpa only [left_eq_add] using eq'
  exact (smul_eq_zero.mp z).resolve_left hr.ne'
#print axioms physicalShell_avoids_boundaryPoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
