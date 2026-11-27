import AccountingCore

open AccountingCore

def cash : Key := ⟨"cash", "JPY"⟩
def capital : Key := ⟨"capital", "JPY"⟩
def sales : Key := ⟨"sales", "JPY"⟩
def sample : Input :=
  { units := [⟨"JPY", 0⟩], opening := [⟨cash, 100⟩, ⟨capital, -100⟩],
    entries := [⟨"sale-1", [⟨cash, 30⟩, ⟨sales, -30⟩]⟩] }

#guard (rowFor sample cash).closing == 130
#guard (rowFor sample cash).debit == 30
#guard (rowFor sample sales).credit == 30
#guard turnover [⟨cash, 20⟩, ⟨cash, -5⟩, ⟨cash, 0⟩, ⟨⟨"cash", "USD"⟩, 99⟩] cash == (20, 5)

private def sampleResult := calculate sample
#guard checkResult sample sampleResult
#guard !checkResult sample { sampleResult with rows := [] }
#guard !checkResult sample { sampleResult with rows := sampleResult.rows ++ sampleResult.rows }
#guard !checkResult sample { sampleResult with carryForward := [] }
#guard checkResult sample { rows := sampleResult.rows.reverse,
                            carryForward := sampleResult.carryForward.reverse }
#guard net (reversePostings [⟨cash, 30⟩, ⟨sales, -30⟩]) cash == -30
#guard unitTotal [⟨⟨"cash", "JPY"⟩, 10⟩, ⟨⟨"cash", "USD"⟩, -10⟩] "JPY" == 10

private def sampleReporting : Reporting :=
  { accounts := [⟨"cash", .cash⟩, ⟨"capital", .equity⟩, ⟨"sales", .revenue⟩],
    cashAllocations := [⟨"sale-1", 0, [⟨.operating, 30⟩]⟩] }

#guard match calculateStatements sample sampleReporting with
  | .ok { statements := [s] } =>
    s.profitAndLoss.netIncome == 30 &&
    s.balanceSheet.totalEquity == 130 &&
    s.balanceSheet.cashAndEquivalents == 130 &&
    s.cashFlow.closingCash == 130
  | _ => false

#guard (trialBalance sample).toOption.map (·.rows) == some (specifiedRows sample)

#guard match calculateStatements { sample with entries := [⟨"sale-1", [⟨cash, 30⟩]⟩] } sampleReporting with
  | .error message => message == "UNBALANCED_ENTRY:sale-1:JPY"
  | .ok _ => false

#guard
  let entry : Entry :=
    ⟨"movements", [⟨cash, 30⟩, ⟨cash, 5⟩, ⟨sales, -35⟩, ⟨⟨"depreciation", "JPY"⟩, 7⟩,
      ⟨⟨"accumulated-depreciation", "JPY"⟩, -7⟩, ⟨⟨"cash", "USD"⟩, 100⟩, ⟨⟨"loan", "USD"⟩, -100⟩]⟩
  let kindOf : String → AccountKind
    | "cash" => .cash
    | "sales" => .revenue
    | "depreciation" => .expense
    | "loan" => .liability
    | _ => .asset
  let jpy := entryBalanceSheetChange entry ⟨"JPY", 0⟩ kindOf
  let usd := entryBalanceSheetChange entry ⟨"USD", 2⟩ kindOf
  (jpy.assets.total, jpy.liabilities.total, jpy.equity.total, jpy.totalEquity, jpy.periodNetIncome,
    jpy.cashAndEquivalents) == (28, 0, 0, 28, 28, 35) &&
  (usd.assets.total, usd.liabilities.total, usd.totalEquity) == (100, 100, 0)

private def rateExample : RateInput := ⟨12320, 0, 212345, 10000000, ⟨.halfAwayFromZero, 4⟩⟩
#guard (calculateRate rateExample).amount == 2616090
#guard checkRate rateExample ⟨2616090, 4, 2616090400, 10000000⟩
#guard !checkRate rateExample ⟨2616091, 4, 2616090400, 10000000⟩
#guard checkRate rateExample ⟨2616090, 4, 3270113, 12500⟩
#guard !checkRate rateExample ⟨2616090, 4, 3270113, 12501⟩
#guard roundRational (-15) 10 .halfAwayFromZero == -2
#guard roundRational (-15) 10 .ceiling == -1

private def sampleClosing := closingEntries sampleResult.rows ⟨["sales"], "retained", "close"⟩
#guard sampleClosing == [⟨"close", [⟨sales, 30⟩, ⟨⟨"retained", "JPY"⟩, -30⟩]⟩]
#guard (rowFor { sample with entries := sample.entries ++ sampleClosing } sales).closing == 0

def main : IO Unit := IO.println "Core examples and rejection cases passed."
