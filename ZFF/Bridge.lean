import ZFF.Limit
import ZFF.Calculus
import ZFF.Hull

namespace ZFF
universe u v
variable {M : Type u} {B : Base M} {S P : M}
namespace Strategy
variable {I : Type v} (G : Strategy B S P I) (f : Nat → List M → M)

theorem subcomparison
    (pow : ∀ x, B.mem x P ↔ Sub B x S)
    (edge : ∀ R x y : Subtype (G.inside f),
      Edge (restricted B (G.inside f)) R x y ↔ Edge B R.val x.val y.val)
    (sub : ∀ x y : Subtype (G.inside f),
      Sub (restricted B (G.inside f)) x y ↔ Sub B x.val y.val)
    (s : Subtype (G.inside f)) (hs : s.val = S) :
    Nonempty (Comparison (restricted B (G.inside f)) s) := by
  let A := Subtype (G.inside f)
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice (G.complete f)
  have T (x : A) (hx : B.mem x.val S) : (G.limit f).pt x.val (F x).val := by
    obtain ⟨_,_,_,h,_⟩ := hF x
    exact h hx
  have mem (x : A) : (restricted B (G.inside f)).mem x s ↔ B.mem x.val S := by
    change B.mem x.val s.val ↔ _
    rw [hs]
  have subS (x : A) : Sub (restricted B (G.inside f)) x s ↔ Sub B x.val S :=
    (sub x s).trans (by rw [hs])
  have v := G.valid_limit f
  refine ⟨⟨F, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact (subS (F x)).mpr ((pow _).mp (v.points _ _ (T x ((mem x).mp hx))).2)
  · intro x y hx hy he
    exact Subtype.ext ((v.equal _ _ _ _ (T x ((mem x).mp hx)) (T y ((mem y).mp hy))).mpr (congrArg Subtype.val he))
  · intro y hy
    obtain ⟨d,_,_,_,h,_⟩ := hF y
    have p := h ((pow _).mpr ((subS y).mp hy))
    have hd := (v.points _ _ p).1
    exact ⟨d,(mem d).mpr hd,Subtype.ext ((v.equal _ _ _ _ (T d hd) p).mp rfl)⟩
  · intro R
    obtain ⟨_,Q,_,_,_,h,_⟩ := hF R
    refine ⟨Q, fun x y hx hy => ?_⟩
    exact (edge _ _ _).trans ((v.test _ _ _ _ _ _ h (T x ((mem x).mp hx)) (T y ((mem y).mp hy))).symm.trans
      (edge R x y).symm)
  · intro Q
    obtain ⟨_,_,R,_,_,_,h⟩ := hF Q
    refine ⟨R, fun x y hx hy => ?_⟩
    exact (edge R x y).trans ((v.test _ _ _ _ _ _ h (T x ((mem x).mp hx)) (T y ((mem y).mp hy))).trans
      (edge _ _ _).symm)

theorem toModel (g : Strategy B S P I) (z : ZF B)
    (pow : ∀ x, B.mem x P ↔ Sub B x S) : HasModel.{u} := by
  obtain ⟨f,h⟩ := skolem z
  obtain ⟨zf,edge,sub⟩ := h (g.inside f) (g.closed_under f)
  let s : Subtype (g.inside f) := ⟨S,0,by simp [stages]⟩
  obtain ⟨C⟩ := g.subcomparison f pow edge sub s rfl
  exact Comparison.hasModel zf C
end Strategy

/-- The local existence problem involves only pure ZF structures
    and finite plays. It contains neither F nor the target axioms. -/
def FiniteComparisons : Prop := ∀ n, Nonempty (Instance.{u} n)

theorem model_of_finite (h : FiniteComparisons.{u}) : HasModel.{u} := by
  let w : ∀ n, Instance.{u} n := fun i => Classical.choice (h i)
  obtain ⟨D⟩ := freeFilter_exists
  let M := fun i => (w i).M
  let B : ∀ i, Base (M i) := fun i => (w i).B
  let S : ∀ i, M i := fun i => (w i).S
  let P : ∀ i, M i := fun i => (w i).P
  exact (Limit.strategy D B S P (fun i => (w i).win)).toModel
    (UProd.zf D B (fun i => (w i).zf))
    (Limit.power D B S P (fun i => (w i).pow))

theorem con_of_finite (h : FiniteComparisons.{u}) : Con :=
  con_of_model (model_of_finite h)

end ZFF
